-- Prove2me | Theorems.hex_84.hex_06.Thm_Nonadditivity_CatalogueSubmission_flagged_noise_support_error
-- name    : Nonadditivity.CatalogueSubmission.flagged_noise_support_error
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T01:29:43.098925+00:00
-- url     : https://prove2.me/theorems/840675c7-fea5-54b2-84f8-2b398948f7ef
-- title:
--   Error bound for the full flag and noise-support sum of the Bell code
-- statement:
--   Let the mask retain each of $m$ coordinates with probability $l$, and let the second flag be uniform on a finite nonempty set. Each retained coordinate admits $\lfloor\sqrt p\rfloor$ possible errors, and each omitted coordinate admits all $p$ field elements. For any joint weights with the prescribed flag marginal, averaging the clipped support fraction over both flags and all noise words satisfies the explicit one-shot error bound. The field dimension and both exponents are the same as in the scalar mask estimate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/OneShotPhysicalCode.lean#L38

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

open Finset
open scoped Classical
noncomputable section

theorem Nonadditivity.CatalogueSubmission.flagged_noise_support_error {p m : ℕ} [Fact p.Prime] {F : Type*} [Fintype F] [Nonempty F]
    (l g : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (hg : 0 < g)
    (hW : 0 < Real.logb 2 ((p:ℝ)/Nat.sqrt p)) (rate : g/2 ≤ l*Real.logb 2 ((p:ℝ)/Nat.sqrt p))
    (lists : F → Fin m → Finset (ZMod p)) (sizes : ∀ a i, (lists a i).card = Nat.sqrt p)
    (mass : ((Fin m → Bool) × F) → (Fin m → ZMod p) → ℝ)
    (total : ∀ b a, ∑ z, mass (b,a) z =
        (∏ i, if b i then l else 1-l) * (Fintype.card F : ℝ)⁻¹) :
    let W := Real.logb 2 ((p:ℝ)/Nat.sqrt p)
    let j := ⌊(m:ℝ)*(l*W-g/2)/Real.logb 2 p⌋₊
    let support := fun f : (Fin m → Bool) × F =>
      Fintype.piFinset (fun i => if f.1 i then lists f.2 i else Finset.univ)
    (∑ f, (∑ z, mass f z) * min 1 ((((p^j-1 : ℕ):ℝ) * (support f).card)/(p:ℝ)^m)) ≤
      Real.exp (-(m:ℝ)*g^2/(8*W^2)) + (2:ℝ)^(-(m:ℝ)*g/4) := by sorry
