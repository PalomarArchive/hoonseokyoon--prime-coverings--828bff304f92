/-
Copyright 2026 The Formal Conjectures Authors (prime-covering definitions).
Copyright 2026 Rahil Banthia (adaptation).
Copyright 2026 Hoonseok Yoon (real cutoff, individual lengths, survivors and statements).
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.PrimeFin
import Upstream.Main
/-!
# Arbitrary logarithmic savings for prime coverings and Jacobsthal's function

H. Yoon, Theorems 1.1 and 1.2, DOI 10.5281/zenodo.25373124.
All logarithms are natural. A residue assignment need not be reduced.
-/

@[expose] public section
noncomputable section
namespace AllLogPowers
open Filter Asymptotics

/-- One residue class per prime up to the real cutoff covers the integers from 1 to y. -/
def Covered (x : ℝ) (y : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ ⌊x⌋₊, p.Prime ∧ m ≡ f p [MOD p]

/-- The greatest achievable length, using the floor of x as the prime cutoff. -/
def Y (x : ℝ) : ℕ := sSup {y : ℕ | Covered x y}

/-- Least length for which every interval of consecutive integers contains a number
coprime to n. We use this function only at positive moduli. -/
def j (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ u : ℤ, ∃ i : ℕ, i < m ∧ (u + i).natAbs.Coprime n}

/-- The supremum over positive moduli with at most k distinct prime factors. -/
def h (k : ℕ) : ℕ :=
  sSup {l : ℕ | ∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧ l = j n}

/-- Theorem 1.1. For each fixed positive real exponent the two bounds hold.
The constants and starting points of the bounds may depend on that exponent. -/
theorem logarithmic_powers (A : ℝ) (hA : 0 < A) :
    ((fun x : ℝ => (Y x : ℝ)) =O[atTop] (fun x : ℝ => x ^ 2 / (Real.log x) ^ A)) ∧
    ((fun k : ℕ => (h k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ 2 / (Real.log k) ^ A)) :=
  PrimeCover.paper_proof A hA

/-- Primes in the closed interval [2,x]. -/
def primesUpTo (x : ℕ) : Finset ℕ := (Finset.Icc 2 x).filter Nat.Prime

/-- The integers in [1,N] avoiding all assigned classes at primes up to x. -/
def survivors (x N : ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => ∀ p ∈ primesUpTo x, ¬ n ≡ f p [MOD p]

/-- Small-prime cutoff in equation (1.1). -/
def w (z : ℝ) : ℝ := Real.log z / (Real.log (Real.log z)) ^ 2

/-- Logarithmic scale in equation (1.1). -/
def B (z : ℝ) : ℝ := Real.log z / Real.log (w z)

/-- Small-prime density, including the factor at 2 once w is at least 2. -/
def V₀ (z : ℝ) : ℝ := ∏ p ∈ primesUpTo ⌊w z⌋₊, (1 - 1 / (p : ℝ))

/-- The length N in equation (1.1). -/
def lengthAt (A z : ℝ) : ℕ := ⌊z ^ 2 / (Real.log z) ^ A⌋₊

/-- Theorem 1.2. One absolute c works for every fixed A at least 2.
The threshold for z can depend on A and is uniform over all assignments f. -/
theorem many_survivors :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 2 ≤ A → ∀ᶠ z : ℝ in atTop,
      ∀ f : ℕ → ℕ, c * (lengthAt A z : ℝ) * V₀ z / (B z) ^ 2 ≤
        ((survivors ⌊z⌋₊ (lengthAt A z) f).card : ℝ) :=
  PrimeCover.main_proof.1

end AllLogPowers
