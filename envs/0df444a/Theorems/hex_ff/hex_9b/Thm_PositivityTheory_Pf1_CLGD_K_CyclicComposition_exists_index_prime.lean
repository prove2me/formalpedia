-- Prove2me | Theorems.hex_ff.hex_9b.Thm_PositivityTheory_Pf1_CLGD_K_CyclicComposition_exists_index_prime
-- name    : PositivityTheory.Pf1.CLGD.K.CyclicComposition.exists_index_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:49.972904+00:00
-- url     : https://prove2.me/theorems/ff9b720e-d22f-50fa-b5cd-4d57b8b749ad
-- title:
--   Cyclic Composition: exists index prime
-- statement:
--   The Cyclic Composition construction uses the exists index prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CyclicComposition.lean#L49-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CyclicComposition.lean#L49-L70

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_3b.hex_af.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicComposition
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.CyclicComposition
variable {Γ : Type*} [Group Γ]

theorem PositivityTheory.Pf1.CLGD.K.CyclicComposition.exists_index_prime {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card Q) : ∃ K : Subgroup Q, K.Normal ∧ K.index = p := by sorry
