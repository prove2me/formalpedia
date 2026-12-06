-- Prove2me | Theorems.hex_e3.hex_0b.Thm_GlobalTheory_JSPrinBound_exists_map_of_subquotient
-- name    : GlobalTheory.JSPrinBound.exists_map_of_subquotient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:58:06.492696+00:00
-- url     : https://prove2.me/theorems/e30b9f11-ae6b-5b11-8a5c-0a119c816be2
-- title:
--   JSPrin Bound: exists map of subquotient
-- statement:
--   The JSPrin Bound construction uses the exists map of subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesIrreducible.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesIrreducible.lean#L19-L46

import Mathlib
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesIrreducibleUnramStatement
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesSatakeParametersStatement
import Definitions.hex_a0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRepUnitaryTwistExistsStatement
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducible
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.JSPrinBound
open GlobalTheory.SmGL GlobalTheory.CuspRep

theorem GlobalTheory.JSPrinBound.exists_map_of_subquotient {G V W U : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V} {Q : Representation ℂ G W}
    {σ : Representation ℂ G U} (hρ : ρ.IsIrreducible) (hQ : GlobalTheory.SmGL.IsSubquotient Q ρ) (f : Q.IntertwiningMap σ)
    (hf : f ≠ 0) : ∃ F : V →ₗ[ℂ] U, F ≠ 0 ∧ ∀ g v, F (ρ g v) = σ g (F v) := by sorry
