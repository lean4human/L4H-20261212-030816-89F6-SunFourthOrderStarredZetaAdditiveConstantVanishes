import Mathlib

open scoped BigOperators Topology

def wishpool_target_prop : Prop :=
  let z : ℂ := -Complex.I
  let omega : ℕ → ℕ := fun n => n.factorization.sum (fun _ exponent => exponent)
  let h : ℂ :=
    (∏' p : ℕ, if Nat.Prime p then
      (1 - z / (p : ℂ))⁻¹ * Complex.cpow (1 - 1 / (p : ℂ)) z
      else 1) / Complex.Gamma (1 + z)
  Filter.Tendsto
    (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), z ^ omega n / (n : ℂ)) -
        h * Complex.cpow (Real.log x : ℂ) z)
    Filter.atTop (𝓝 (0 : ℂ))
