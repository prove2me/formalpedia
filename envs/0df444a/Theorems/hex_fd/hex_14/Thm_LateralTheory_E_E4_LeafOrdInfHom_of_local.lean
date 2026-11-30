-- Prove2me | Theorems.hex_fd.hex_14.Thm_LateralTheory_E_E4_LeafOrdInfHom_of_local
-- name    : LateralTheory.E.E4.LeafOrdInfHom_of_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:09.929807+00:00
-- url     : https://prove2.me/theorems/fd143be4-3c49-515b-adc1-7e678d2e66ba
-- title:
--   E4: Leaf Ord Inf Hom of local
-- statement:
--   The E4 construction uses the Leaf Ord Inf Hom of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfHomPf.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfHomPf.lean#L158-L163

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial

theorem LateralTheory.E.E4.LeafOrdInfHom_of_local (hO : LeafOrdInfLocal) : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
  [Algebra k B] [Algebra.FiniteType k B] (g : Polynomial k →ₐ[k] B), Function.Injective g → g.Finite →
  ∃ (n : ℕ) (φ : Bˣ →* Multiplicative (Fin n → ℤ)), ∀ u : Bˣ, φ u = 1 →
    IsIntegral (Algebra.adjoin k {(algebraMap B (FractionRing B) (g Polynomial.X))⁻¹})
      (algebraMap B (FractionRing B) (u : B)) := by sorry
