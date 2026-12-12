-- Prove2me | Theorems.hex_f1.hex_23.Thm_GlobalTheory_GtHodge_exact_of_span
-- name    : GlobalTheory.GtHodge.exact_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:36:35.574069+00:00
-- url     : https://prove2.me/theorems/f12372ed-771f-50ec-b279-ba669aaf5b66
-- title:
--   Gt Hodge: exact of span
-- statement:
--   The Gt Hodge construction uses the exact of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianHodgeBundleIso.lean#L74-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianHodgeBundleIso.lean#L74-L92

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_6b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianHodgeBundleIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.Conormal GlobalTheory.LieVB GlobalTheory.SiegelTor
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.GtHodge
variable {R A C X : Type} [CommRing R] [CommRing A] [CommRing C] [AddCommGroup X]
  (φ : A →+* C) (v : Multiplicative X →* C)

theorem GlobalTheory.GtHodge.exact_of_span {M N P κ : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] [Fintype κ] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hfg : ∀ x, g (f x) = 0) (c : Module.Basis κ R P) (t : κ → N) (w : κ → Rˣ)
    (ht : ∀ k, g (t k) = (w k : R) • c k)
    (hs : ∀ y, y ∈ LinearMap.range f ⊔ Submodule.span R (Set.range t)) :
    Function.Exact f g ∧ Function.Surjective g := by sorry
