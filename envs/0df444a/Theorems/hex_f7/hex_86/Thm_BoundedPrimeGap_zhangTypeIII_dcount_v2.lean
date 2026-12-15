-- Prove2me | Theorems.hex_f7.hex_86.Thm_BoundedPrimeGap_zhangTypeIII_dcount_v2
-- name    : BoundedPrimeGap.zhangTypeIII_dcount_v2
-- status  : Open
-- author  : @amenyxia
-- created : 2026-12-15T14:37:54.608378+00:00
-- url     : https://prove2.me/theorems/f786289b-e7ca-58b1-98eb-c2ca3a917944
-- title:
--   3e77 L02: divisor/class count bound
-- statement:
--   3e77 L02: divisor/class count bound
-- source:
--   orchestrator inline-publish

import Mathlib

-- inlined local definitions (platform Def modules are empty shells)
/-- The diameter h_{k-1} - h_0 of a tuple of offsets. -/
noncomputable def diameter {k : ℕ} (h : Fin k → ℕ) : ℕ :=
  sSup (Set.range h) - sInf (Set.range h)

/-- Paper §2, after (2.2): C_i(d) = { c : 1 <= c <= d, (c,d)=1,
    P(c-h_i) == 0 (mod d) }.  The last condition is written as the integer
    divisibility d | prod_j (c + h_j - h_i), which is P(c-h_i).  Taking
    c in range d already encodes 1 <= c <= d up to the representative c=d,
    which is coprime to d only when d=1 (a harmless boundary case). -/
def zhangCi (d : ℕ) {k : ℕ} (h : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.range d).filter (fun c =>
    c.Coprime d ∧ ((d : ℤ) ∣ ∏ j : Fin k, ((c : ℤ) + (h j : ℤ) - (h i : ℤ))))

/-- Paper §2: varpi = 1/1168, the exponent in D = x^{1/4+varpi}. -/
noncomputable def zhangVarpi : ℝ := (1 : ℝ) / 1168

/-- An admissible k-tuple: k strictly increasing offsets whose residues never cover
    all residue classes modulo any prime. Natural-number offsets lose no generality:
    an integer tuple can be translated to this form without changing its diameter. -/
def IsAdmissible {k : ℕ} (h : Fin k → ℕ) : Prop :=
  StrictMono h ∧ ∀ p : ℕ, p.Prime → ¬ Function.Surjective (fun i : Fin k => (h i : ZMod p))

/-- Paper (2.5): D = x^{1/4+varpi}. -/
noncomputable def zhangD (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((1 : ℝ) / 4 + zhangVarpi)

/-- Paper (2.9): P = product of the primes p < D_1 = x^{varpi}. -/
noncomputable def zhangP (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range x).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x : ℝ) ^ zhangVarpi), p

open Filter
open Topology

namespace BoundedPrimeGap

/-- Weighted counting for the Type III index sets: eventually
`∑_{d ∈ [x^{1/2−1/1000}, (zhangD x)²) ∩ divisors (zhangP x)} ∑_{i : Fin 3500000}
 |zhangCi d h i| / d ≤ 3·log x`.
Strategy: c-counts from `IsAdmissible h` (residue-class systems mod d), d-count from the
construction of `zhangP x`; the 1/d weighting leaves only `O(log x)`. -/

theorem zhangTypeIII_dcount_v2
    (h : Fin 3500000 → ℕ) (hh : IsAdmissible h) :
    ∀ᶠ x : ℕ in atTop,
      ∑ d ∈ (Nat.divisors (zhangP x)).filter
          (fun d : ℕ => (x:ℝ)^(1/2 - 1/1000) ≤ (d:ℝ) ∧ (d:ℝ) < (zhangD x)^(2:ℕ)),
        ∑ i : Fin 3500000, ((zhangCi d h i).card : ℝ) / (d:ℝ) ≤
          3 * Real.log x := by sorry
