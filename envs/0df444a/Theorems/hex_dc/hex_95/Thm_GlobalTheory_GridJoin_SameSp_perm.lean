-- Prove2me | Theorems.hex_dc.hex_95.Thm_GlobalTheory_GridJoin_SameSp_perm
-- name    : GlobalTheory.GridJoin.SameSp.perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:46.465713+00:00
-- url     : https://prove2.me/theorems/dc9546fe-5a93-5535-8b96-a4d128e5fbc6
-- title:
--   Same Sp: perm
-- statement:
--   The Same Sp construction uses the perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L309-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L309-L315

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.GridJoin.SameSp.perm {V V' : HSp D} (h : SameSp V V') {b : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    {b' : D.what₂.Tau → Matrix (Fin V'.rank) (Fin V'.rank) ℂ} (e : HEq b' b) (σ' : D.what₂.Tau → Equiv.Perm (Fin V'.rank)) :
    ∃ σ : D.what₂.Tau → Equiv.Perm (Fin V.rank),
      HEq (fun τ => (b' τ).submatrix id (σ' τ)) (fun τ => (b τ).submatrix id (σ τ)) := by sorry
