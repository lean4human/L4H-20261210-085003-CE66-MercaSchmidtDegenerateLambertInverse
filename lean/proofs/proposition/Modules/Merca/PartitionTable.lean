/-
Adapted the bounded partition recurrence and its certificate from
https://github.com/the-omega-institute/trureturing/blob/6f93dc58982a3a33ee8bc19d376ca5477426397a/D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation.lean
Copyright 2026 The Omega Institute. SPDX-License-Identifier: Apache-2.0.
See the repository LICENSE for the Apache License, Version 2.0.
The adaptation identifies the computed table with the registered partition count.
-/

import Target

open Finset

namespace Merca

private def boundedCount (m n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (· ≤ m)).card

private theorem bounded_eq_card (m n : ℕ) (h : n ≤ m) :
    boundedCount m n = Fintype.card (Nat.Partition n) := by
  unfold boundedCount Nat.Partition.restricted
  rw [filter_true_of_mem]
  · rfl
  · intro p _ a ha
    exact (p.le_of_mem_parts ha).trans h

private theorem bounded_zero (n : ℕ) :
    boundedCount 0 n = if n = 0 then 1 else 0 := by
  split
  · next hn => subst n; rw [bounded_eq_card 0 0 le_rfl]; simp
  · next hn =>
    rw [boundedCount, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hall := (mem_filter.mp hp).2
    have hempty : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha =>
      (Nat.not_lt_of_ge (hall a ha)) (p.parts_pos ha)
    have hs := p.parts_sum
    simp [hempty, Ne.symm hn] at hs

private theorem bounded_succ (m n : ℕ) :
    boundedCount (m + 1) n = boundedCount m n +
      if m + 1 ≤ n then boundedCount (m + 1) (n - (m + 1)) else 0 := by
  let S := Nat.Partition.restricted n (· ≤ m + 1)
  let T := S.filter fun p => m + 1 ∈ p.parts
  have hcomplement : S.filter (fun p => ¬ m + 1 ∈ p.parts) =
      Nat.Partition.restricted n (· ≤ m) := by
    ext p
    simp only [S, Nat.Partition.restricted, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, hno⟩ a ha
      have := h a ha
      have : a ≠ m + 1 := fun he => hno (he ▸ ha)
      omega
    · intro h
      exact ⟨fun a ha => (h a ha).trans (Nat.le_succ _), fun ha => by have := h _ ha; omega⟩
  have hsplit := card_filter_add_card_filter_not (s := S) (fun p => m + 1 ∈ p.parts)
  rw [hcomplement] at hsplit
  have hsplit' : T.card + boundedCount m n = boundedCount (m + 1) n := hsplit
  rw [← hsplit', add_comm]
  congr 1
  split
  · next hn =>
    let e := Nat.Partition.partitionWithPartEquiv (show 1 ≤ m + 1 by omega) hn
    have hcard : T.card =
        Fintype.card { p : { p : Nat.Partition n // m + 1 ∈ p.parts } //
          ∀ a ∈ p.1.parts, a ≤ m + 1 } := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact {
        toFun := fun p => ⟨⟨p.1, (mem_filter.mp p.2).2⟩,
          (mem_filter.mp (mem_filter.mp p.2).1).2⟩
        invFun := fun p => ⟨p.1.1, mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, p.2⟩, p.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hcard]
    have he : ∀ p : { p : Nat.Partition n // m + 1 ∈ p.parts },
        (∀ a ∈ p.1.parts, a ≤ m + 1) ↔ ∀ a ∈ (e p).parts, a ≤ m + 1 := by
      intro p
      rw [show (e p).parts = p.1.parts.erase (m + 1) by
        exact Nat.Partition.partitionWithPartEquiv_apply_parts _ _ _]
      constructor
      · intro h a ha
        exact h a (Multiset.erase_subset _ _ ha)
      · intro h a ha
        rw [← Multiset.cons_erase p.2, Multiset.mem_cons] at ha
        rcases ha with rfl | ha
        · exact le_rfl
        · exact h a ha
    rw [Fintype.card_congr (e.subtypeEquiv (q := fun p => ∀ a ∈ p.parts, a ≤ m + 1) he)]
    exact Fintype.card_of_finset'
      (p := { p : Nat.Partition (n - (m + 1)) | ∀ a ∈ p.parts, a ≤ m + 1 })
      (Nat.Partition.restricted _ (· ≤ m + 1))
      (by intro p; simp [Nat.Partition.restricted])
  · next hn =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hn (p.le_of_mem_parts (mem_filter.mp hp).2)

private def fillPartitionRow {width : ℕ} (m : ℕ) (prev : Vector ℕ width) :
    ℕ → Vector ℕ width
  | 0 => prev
  | t + 1 =>
    if ht : t < width then
      let row := fillPartitionRow m prev t
      row.set t (prev[t] + if hm : m + 1 ≤ t then row[t - (m + 1)]'(by omega) else 0)
    else prev

private theorem fillPartitionRow_correct {width : ℕ} (m : ℕ) (prev : Vector ℕ width)
    (hprev : ∀ i : Fin width, prev[i.val] = boundedCount m i) (t : ℕ) (ht : t ≤ width)
    (i : Fin width) (hi : i.val < t) :
    (fillPartitionRow m prev t)[i.val] = boundedCount (m + 1) i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    have htw : t < width := by omega
    rw [fillPartitionRow, dite_eq_left htw]
    by_cases hit : i.val = t
    · obtain ⟨j, hj⟩ := i
      dsimp at hit
      subst j
      rw [Vector.getElem_set_self, bounded_succ, hprev ⟨t, htw⟩]
      congr 1
      split
      · next hm =>
        exact ih (by omega) ⟨t - (m + 1), by omega⟩ (by simp; omega)
      · rfl
    · rw [Vector.getElem_set_ne htw i.isLt (Ne.symm hit)]
      exact ih (by omega) i (by omega)

private def partitionRow (width : ℕ) : ℕ → Vector ℕ width
  | 0 => Vector.ofFn fun i => if i.val = 0 then 1 else 0
  | m + 1 => fillPartitionRow m (partitionRow width m) width

private theorem partitionRow_correct (width m : ℕ) (i : Fin width) :
    (partitionRow width m)[i.val] = boundedCount m i := by
  induction m generalizing i with
  | zero => simp [partitionRow, bounded_zero]
  | succ m ih => exact fillPartitionRow_correct m _ ih width le_rfl i i.isLt

def fastPartition (row : Vector ℕ 60) (n : ℤ) : ℤ :=
  if 0 ≤ n then if h : n.toNat < 60 then (row[n.toNat] : ℤ) else 0 else 0

private theorem fastPartition_correct (n : ℤ) (hn : n < 60) :
    fastPartition (partitionRow 60 59) n = mercaSchmidtPartition n := by
  simp only [fastPartition, mercaSchmidtPartition]
  split
  · next h =>
    have hi : n.toNat < 60 := by omega
    rw [dite_eq_left hi, partitionRow_correct 60 59 ⟨n.toNat, hi⟩,
      bounded_eq_card _ _ (by omega)]
    simp [Nat.Partition.restricted]
  · rfl

theorem partition_pos {n : ℤ} (hn : 0 ≤ n) : 0 < mercaSchmidtPartition n := by
  rw [mercaSchmidtPartition, ite_eq_left hn]
  simpa [Nat.Partition.restricted] using
    (show 0 < (Fintype.card (Nat.Partition n.toNat) : ℤ) by exact_mod_cast Fintype.card_pos)

private def advancePartitionRow {width : ℕ} (m : ℕ) (prev : Vector ℕ width) :
    ℕ → Vector ℕ width
  | 0 => prev
  | steps + 1 => fillPartitionRow (m + steps) (advancePartitionRow m prev steps) width

private theorem advancePartitionRow_eq (width m steps : ℕ) :
    advancePartitionRow m (partitionRow width m) steps = partitionRow width (m + steps) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp only [advancePartitionRow, ih, partitionRow]
    rfl

private theorem partitionRow_advance (m steps : ℕ) (row : Vector ℕ 60)
    (h : partitionRow 60 m = row) :
    partitionRow 60 (m + steps) = advancePartitionRow m row steps := by
  rw [← h, advancePartitionRow_eq]

private def table0 : Vector ℕ 60 := partitionRow 60 0


private def table8 : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 29,
    40, 52, 70, 89, 116, 146, 186, 230, 288, 352,
    434, 525, 638, 764, 919, 1090, 1297, 1527, 1801, 2104,
    2462, 2857, 3319, 3828, 4417, 5066, 5812, 6630, 7564, 8588,
    9749, 11018, 12450, 14012, 15765, 17674, 19805, 22122, 24699, 27493,
    30588, 33940, 37638, 41635, 46031, 50774, 55974, 61575, 67696, 74280].toArray, rfl⟩

private theorem table8_eq_step :
    advancePartitionRow 0 table0 8 = table8 := by
  decide +kernel

private def table16 : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 30,
    42, 56, 77, 101, 135, 176, 231, 296, 383, 486,
    620, 780, 983, 1225, 1530, 1891, 2339, 2871, 3523, 4293,
    5231, 6334, 7665, 9228, 11098, 13287, 15892, 18928, 22518, 26694,
    31603, 37292, 43951, 51643, 60603, 70927, 82898, 96650, 112540, 130738,
    151685, 175618, 203067, 234343, 270105, 310748, 357075, 409603, 469300, 536827].toArray, rfl⟩

private theorem table16_eq_step :
    advancePartitionRow 8 table8 8 = table16 := by
  decide +kernel

private def table24 : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 30,
    42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
    627, 792, 1002, 1255, 1575, 1957, 2434, 3006, 3711, 4553,
    5585, 6812, 8304, 10076, 12213, 14744, 17782, 21365, 25642, 30677,
    36654, 43668, 51962, 61664, 73088, 86420, 102052, 120246, 141510, 166187,
    194930, 228212, 266849, 311476, 363139, 422664, 491380, 570381, 661330, 765661].toArray, rfl⟩

private theorem table24_eq_step :
    advancePartitionRow 16 table16 8 = table24 := by
  decide +kernel

private def table32 : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 30,
    42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
    627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565,
    5604, 6842, 8349, 10142, 12308, 14879, 17970, 21625, 25996, 31155,
    37293, 44516, 53077, 63122, 74980, 88862, 105185, 124246, 146589, 172610,
    203014, 238346, 279502, 327217, 382649, 446768, 521060, 606816, 705924, 820088].toArray, rfl⟩

private theorem table32_eq_step :
    advancePartitionRow 24 table24 8 = table32 := by
  decide +kernel

private def table40 : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 30,
    42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
    627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565,
    5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185,
    37338, 44582, 53172, 63257, 75168, 89122, 105539, 124724, 147228, 173458,
    204129, 239804, 281394, 329659, 385782, 450768, 526139, 613239, 714008, 830223].toArray, rfl⟩

private theorem table40_eq_step :
    advancePartitionRow 32 table32 8 = table40 := by
  decide +kernel

private def table48 : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 30,
    42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
    627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565,
    5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185,
    37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173524,
    204224, 239939, 281582, 329919, 386136, 451246, 526778, 614087, 715123, 831681].toArray, rfl⟩

private theorem table48_eq_step :
    advancePartitionRow 40 table40 8 = table48 := by
  decide +kernel

private def table56 : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 30,
    42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
    627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565,
    5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185,
    37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525,
    204226, 239943, 281589, 329931, 386155, 451276, 526823, 614153, 715218, 831816].toArray, rfl⟩

private theorem table56_eq_step :
    advancePartitionRow 48 table48 8 = table56 := by
  decide +kernel

def partitionValues : Vector ℕ 60 :=
  ⟨[1, 1, 2, 3, 5, 7, 11, 15, 22, 30,
    42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
    627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565,
    5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185,
    37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525,
    204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820].toArray, rfl⟩

private theorem partitionValues_eq_step :
    advancePartitionRow 56 table56 3 = partitionValues := by
  decide +kernel

private theorem table8_eq : partitionRow 60 8 = table8 :=
  (partitionRow_advance 0 8 table0 rfl).trans table8_eq_step

private theorem table16_eq : partitionRow 60 16 = table16 :=
  (partitionRow_advance 8 8 table8 table8_eq).trans table16_eq_step

private theorem table24_eq : partitionRow 60 24 = table24 :=
  (partitionRow_advance 16 8 table16 table16_eq).trans table24_eq_step

private theorem table32_eq : partitionRow 60 32 = table32 :=
  (partitionRow_advance 24 8 table24 table24_eq).trans table32_eq_step

private theorem table40_eq : partitionRow 60 40 = table40 :=
  (partitionRow_advance 32 8 table32 table32_eq).trans table40_eq_step

private theorem table48_eq : partitionRow 60 48 = table48 :=
  (partitionRow_advance 40 8 table40 table40_eq).trans table48_eq_step

private theorem table56_eq : partitionRow 60 56 = table56 :=
  (partitionRow_advance 48 8 table48 table48_eq).trans table56_eq_step

private theorem partitionValues_eq : partitionRow 60 59 = partitionValues :=
  (partitionRow_advance 56 3 table56 table56_eq).trans partitionValues_eq_step

theorem partition_eq (n : ℤ) (hn : n < 60) :
    mercaSchmidtPartition n = fastPartition partitionValues n := by
  rw [← partitionValues_eq, fastPartition_correct n hn]

end Merca
