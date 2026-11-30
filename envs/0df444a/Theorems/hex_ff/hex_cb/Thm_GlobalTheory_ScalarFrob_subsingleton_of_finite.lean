-- Prove2me | Theorems.hex_ff.hex_cb.Thm_GlobalTheory_ScalarFrob_subsingleton_of_finite
-- name    : GlobalTheory.ScalarFrob.subsingleton_of_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:14.143388+00:00
-- url     : https://prove2.me/theorems/ffcb0feb-e45a-524f-81c5-da62c3b3429a
-- title:
--   Scalar Frob: subsingleton of finite
-- statement:
--   The Scalar Frob construction uses the subsingleton of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstHalfLocalCohomologyVanishingOfLocalDualityT.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstHalfLocalCohomologyVanishingOfLocalDualityT.lean#L67-L93

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalarStatement
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ScalarFrob
variable {Γ R M : Type} [Group Γ] [TopologicalSpace Γ] [CommRing R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M]

theorem GlobalTheory.ScalarFrob.subsingleton_of_finite [CompactSpace Γ] (rho : Representation R Γ M) (hc : ContAction rho) {l : ℕ} (hl0 : 0 < l)
    (hl : ∀ m : M, ∃ n : ℕ, l ^ n • m = 0)
    (h : ∀ (N : AddSubgroup M) (hN : ∀ g, ∀ m ∈ N, rho g m ∈ N) (n : ℕ) [Module (ZMod (l ^ n)) N] [Finite N], 0 < n →
      Subsingleton (H1 (subRep rho N hN (l ^ n))) ∧ Subsingleton (H2 (subRep rho N hN (l ^ n)))) :
    Subsingleton (H1 rho) ∧ Subsingleton (H2 rho) := by sorry
