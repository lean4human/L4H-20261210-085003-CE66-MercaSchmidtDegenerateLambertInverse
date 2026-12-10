import Mathlib

open scoped BigOperators

/-- Ordinary partition numbers, with zero assigned to negative indices. -/
noncomputable def mercaSchmidtPartition (t : ℤ) : ℤ :=
  if 0 ≤ t then
    ((Nat.Partition.restricted t.toNat (fun _ => True)).card : ℤ)
  else 0

/-- Coefficients of the Euler product times the individual Lambert columns. -/
noncomputable def mercaSchmidtLambertEntry (n k : ℕ) : ℤ :=
  if k ≤ n then
    ∑ r ∈ Finset.range ((n - k) / (2 * k + 1) + 1),
      PowerSeries.coeff (n - k - r * (2 * k + 1)) (PowerSeries.pentagonalSeries ℤ)
  else 0

/-- A term of equation (5) contributes only when its quotient is an integer. -/
noncomputable def mercaSchmidtGatedPartition (k : ℕ) (numerator denominator : ℤ) : ℤ :=
  if numerator % denominator = 0 then
    mercaSchmidtPartition (numerator / denominator - (k : ℤ))
  else 0

/-- The printed right-hand side of equation (5). -/
noncomputable def mercaSchmidtPrintedInverse (n k : ℕ) : ℤ :=
  mercaSchmidtPartition ((n : ℤ) - (k : ℤ))
    - (∑ i ∈ Finset.Icc 1 n,
        mercaSchmidtGatedPartition k ((n : ℤ) - (i : ℤ)) (2 * (i : ℤ) + 1))
    + (∑ m ∈ Finset.Icc 2 n,
        let a := mercaSchmidtPartition ((m : ℤ) + 1)
        let b := mercaSchmidtPartition ((m : ℤ) - 1)
        ∑ i ∈ Finset.Icc 1 n,
          mercaSchmidtGatedPartition k ((n : ℤ) - a * (i : ℤ) - b) (a * (2 * (i : ℤ) + 1)))

/-- The conjectured entries, extended by zero above the diagonal, give a right inverse. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (∑ j ∈ Finset.Icc k n,
        mercaSchmidtLambertEntry n j * mercaSchmidtPrintedInverse j k) =
      (if n = k then (1 : ℤ) else 0)
