import Mathlib

open Polynomial

/-- The multiplier in the binary-polynomial Collatz transformation. -/
noncomputable def GallardoRahavandrainyCollatz312.M : (ZMod 2)[X] :=
  X ^ 2 + X + 1

/-- Remove all factors at the roots 0 and 1. Over ZMod 2, X - 1 = X + 1. -/
noncomputable def GallardoRahavandrainyCollatz312.oddPart (S : (ZMod 2)[X]) :
    (ZMod 2)[X] :=
  S /ₘ (X ^ S.rootMultiplicity 0 * (X - C 1) ^ S.rootMultiplicity 1)

/-- The term A_(2k+1) at zero-based index k in the odd subsequence. -/
noncomputable def GallardoRahavandrainyCollatz312.oddSeq (A : (ZMod 2)[X]) :
    ℕ → (ZMod 2)[X]
  | 0 => GallardoRahavandrainyCollatz312.oddPart A
  | k + 1 => GallardoRahavandrainyCollatz312.oddPart
      (1 + GallardoRahavandrainyCollatz312.M * GallardoRahavandrainyCollatz312.oddSeq A k)

/-- Gallardo and Rahavandrainy's Conjecture 3.12, including its two explicit blocks. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let A : (ZMod 2)[X] := X ^ n + X + 1
    let degreeAt := fun k : ℕ => (GallardoRahavandrainyCollatz312.oddSeq A k).natDegree
    ∀ t : ℕ, 1 ≤ t → 2 ^ (t + 2) < n →
      ∃ k : ℕ,
        (t = 1 → k = 2) ∧
        (t = 2 → k = 4) ∧
        0 < degreeAt k ∧
        ∀ j : ℕ, j < 2 ^ t → degreeAt (k + j) = degreeAt k
