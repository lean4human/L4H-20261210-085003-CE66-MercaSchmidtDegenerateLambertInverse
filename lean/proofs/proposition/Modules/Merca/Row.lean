import Merca.PartitionTable

open Finset

namespace Merca

private def eulerCoeff (n : ℕ) : ℤ :=
  ∑ j ∈ Icc (-6 : ℤ) 6, if pentagonal j = n then (j.negOnePow : ℤ) else 0

private theorem pentagonal_index_bound {j : ℤ} {n : ℕ} (hn : n ≤ 57)
    (hj : pentagonal j = n) : j ∈ Icc (-6 : ℤ) 6 := by
  have h57 : pentagonal j ≤ 57 := hj.trans_le hn
  rw [mem_Icc]
  constructor
  · by_contra! h
    have hmono := pentagonal_strictAntiOn (show j ∈ Set.Iic (0 : ℤ) by simp; omega)
      (show (-6 : ℤ) ∈ Set.Iic 0 by decide) h
    have hboundary : pentagonal (-6) = 57 := by decide
    omega
  · by_contra! h
    have h7 : pentagonal (7 : ℤ) = 70 := by decide
    have hle := pentagonal_strictMonoOn.monotoneOn (show (7 : ℤ) ∈ Set.Ici 0 by decide)
      (show j ∈ Set.Ici (0 : ℤ) by simp; omega) (show (7 : ℤ) ≤ j by omega)
    omega

private theorem eulerCoeff_eq {n : ℕ} (hn : n ≤ 57) :
    (PowerSeries.pentagonalSeries ℤ).coeff n = eulerCoeff n := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨j, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, eulerCoeff, sum_eq_single j]
    · rw [ite_eq_left rfl]
      rfl
    · intro i hi hij
      simp [show pentagonal i ≠ pentagonal j from fun e => hij (pentagonal_injective e)]
    · exact fun hj => False.elim (hj (pentagonal_index_bound hn rfl))
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h, eulerCoeff, sum_eq_zero]
    intro j _
    exact ite_eq_right (fun hj => h ⟨j, hj⟩)

private def row58 (j : ℕ) : ℤ :=
  if j ≤ 58 then
    ∑ r ∈ range ((58 - j) / (2 * j + 1) + 1), eulerCoeff (58 - j - r * (2 * j + 1))
  else 0

private theorem row58_eq {j : ℕ} (hj : 1 ≤ j) :
    mercaSchmidtLambertEntry 58 j = row58 j := by
  unfold mercaSchmidtLambertEntry row58
  split
  · exact sum_congr rfl fun r _ => eulerCoeff_eq (by omega)
  · rfl

private def printed (j : ℕ) : ℤ :=
  let p := fastPartition partitionValues
  p ((j : ℤ) - 1) -
    (∑ i ∈ Icc 1 j,
      if ((j : ℤ) - i) % (2 * (i : ℤ) + 1) = 0 then
        p (((j : ℤ) - i) / (2 * (i : ℤ) + 1) - 1)
      else 0) +
    (∑ m ∈ Icc 2 j, ∑ i ∈ Icc 1 j,
      let a := p ((m : ℤ) + 1)
      let b := p ((m : ℤ) - 1)
      let num := (j : ℤ) - a * i - b
      let den := a * (2 * (i : ℤ) + 1)
      if num % den = 0 then p (num / den - 1) else 0)

private theorem printed_eq {j : ℕ} (hj : j ≤ 58) :
    mercaSchmidtPrintedInverse j 1 = printed j := by
  unfold mercaSchmidtPrintedInverse printed
  rw [partition_eq _ (by omega)]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i hi
    unfold mercaSchmidtGatedPartition
    push_cast
    split
    · apply partition_eq
      have hden : 0 < 2 * (i : ℤ) + 1 := by omega
      have hq : ((j : ℤ) - i) / (2 * (i : ℤ) + 1) < 60 := by
        rw [Int.ediv_lt_iff_lt_mul hden]
        omega
      omega
    · rfl
  · apply sum_congr rfl
    intro m hm
    have hm' := mem_Icc.mp hm
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [← partition_eq ((m : ℤ) + 1) (by omega), ← partition_eq ((m : ℤ) - 1) (by omega)]
    unfold mercaSchmidtGatedPartition
    push_cast
    split
    · apply partition_eq
      let a := mercaSchmidtPartition ((m : ℤ) + 1)
      let b := mercaSchmidtPartition ((m : ℤ) - 1)
      have ha : 0 < a := partition_pos (by omega)
      have hb : 0 < b := partition_pos (by omega)
      have hai : 0 ≤ a * (i : ℤ) := mul_nonneg ha.le (by omega)
      have hden : 0 < a * (2 * (i : ℤ) + 1) := mul_pos ha (by omega)
      have hq : ((j : ℤ) - a * i - b) / (a * (2 * (i : ℤ) + 1)) < 60 := by
        rw [Int.ediv_lt_iff_lt_mul hden]
        omega
      change ((j : ℤ) - a * i - b) / (a * (2 * (i : ℤ) + 1)) - 1 < 60
      omega
    · rfl

private def rowProduct (j : ℕ) : ℤ :=
  let a := row58 j
  if a = 0 then 0 else a * printed j

private theorem rowChecked : (∑ j ∈ Icc 1 58, rowProduct j) = -1 := by
  decide +kernel

theorem counterexample :
    (∑ j ∈ Icc 1 58, mercaSchmidtLambertEntry 58 j * mercaSchmidtPrintedInverse j 1) = -1 := by
  rw [← rowChecked]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj1, hj58⟩ := mem_Icc.mp hj
  rw [row58_eq hj1, printed_eq hj58]
  dsimp only [rowProduct]
  split
  · rename_i h
    rw [h, zero_mul]
  · rfl

end Merca
