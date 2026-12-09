-- Prove2me | Theorems.hex_f1.hex_f3.Thm_GlobalTheory_OneMapRefObj_tieIn_of_fwTie
-- name    : GlobalTheory.OneMapRefObj.tieIn_of_fwTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:51:03.337625+00:00
-- url     : https://prove2.me/theorems/f1f32d26-0049-5f5b-8247-3df01f287c22
-- title:
--   One Map Ref Obj: tie In of fw Tie
-- statement:
--   The One Map Ref Obj construction uses the tie In of fw Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TieInOfFwTie.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TieInOfFwTie.lean#L17-L20

import Mathlib
import Definitions.hex_a0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedFiniteDatumFourierExpansionChainless
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Definitions.hex_d8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TieInOfFwTie
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.OneMapRefObj
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.IndefR.Links Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.OneMapRefObj.tieIn_of_fwTie {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
    {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, Formalism.MainNotions.WeightFamilies.Wt D ((i : ℕ) + 1)}
    {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec} (t : FWTie T R κ v₀) : TieIn T R κ v₀ := by sorry
