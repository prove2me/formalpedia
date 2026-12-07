-- Prove2me | Theorems.hex_de.hex_f8.Thm_GlobalTheory_Mem_R3_RowDeco_redAt_reindex
-- name    : GlobalTheory.Mem.R3.RowDeco.redAt_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:19.799326+00:00
-- url     : https://prove2.me/theorems/def87a35-1322-5bbe-9bef-c40ddcdc07d6
-- title:
--   Row Deco: red At reindex
-- statement:
--   The Row Deco construction uses the red At reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori.lean#L110-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori.lean#L110-L135

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_67.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoRawMulLevelIwahoriReduction
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTupQEqOneIff
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowDeco
open GlobalTheory.Mem.R3.RowAd

theorem GlobalTheory.Mem.R3.RowDeco.redAt_reindex {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {a b : ℕ} (e : Fin a ≃ Fin b)
    (β : GL (Fin a) (E ⊗[F] Formalism.L2.Herm.Af F)) (hβ : β = 1)
    (x : GL (Fin a) (E ⊗[F] Formalism.L2.Herm.Af F)) (hx : x ∈ Formalism.L2.DIV.St β)
    (hx' : Units.map (Matrix.reindexAlgEquiv (E ⊗[F] Formalism.L2.Herm.Af F) (E ⊗[F] Formalism.L2.Herm.Af F) e).toMonoidHom x ∈
      Formalism.L2.DIV.St (1 : GL (Fin b) (E ⊗[F] Formalism.L2.Herm.Af F))) (PP : Formalism.L2.DIV.Pl E) :
    Formalism.L2.DIV.redAt 1 PP ⟨_, hx'⟩ =
      Units.map (Matrix.reindexAlgEquiv (Formalism.L2.DIV.kP PP) (Formalism.L2.DIV.kP PP) e).toMonoidHom (Formalism.L2.DIV.redFn β PP x) := by sorry
