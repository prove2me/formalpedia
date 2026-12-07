-- Prove2me | Theorems.hex_f6.hex_54.Thm_P2M_GlobalTheory_PackLip_rep_mul__15e0aa35383d
-- name    : P2M_GlobalTheory_PackLip_rep_mul__15e0aa35383d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:29:20.603845+00:00
-- url     : https://prove2.me/theorems/f65451a7-bdf4-526e-b6a5-773e2d772fae
-- title:
--   P2 M Global Theory Pack Lip rep mul  15e0aa35383d: P2 M Global Theory Pack Lip rep mul  15e0aa35383d
-- statement:
--   The P2 M Global Theory Pack Lip rep mul  15e0aa35383d construction uses the P2 M Global Theory Pack Lip rep mul  15e0aa35383d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothVectorMatrixCoeffIntegrable.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothVectorMatrixCoeffIntegrable.lean#L101-L104

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_9e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVectorMatrixCoeffIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackLip
open Formalism.MainNotions.S GlobalTheory.Ell
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_PackLip_rep_mul__15e0aa35383d (hπ : IsURepOn (UJset ε) π) {g g' : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) (hg' : g' ∈ UJset ε)
    (w : H) : π (g * g') w = π g (π g' w) := by sorry

alias «GlobalTheory».«PackLip».«rep_mul'» := P2M_GlobalTheory_PackLip_rep_mul__15e0aa35383d
