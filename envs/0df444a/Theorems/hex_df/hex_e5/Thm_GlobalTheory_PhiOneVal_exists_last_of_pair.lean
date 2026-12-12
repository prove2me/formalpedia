-- Prove2me | Theorems.hex_df.hex_e5.Thm_GlobalTheory_PhiOneVal_exists_last_of_pair
-- name    : GlobalTheory.PhiOneVal.exists_last_of_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:13:36.684763+00:00
-- url     : https://prove2.me/theorems/dfe503d1-1272-5adb-8775-f65df15978b0
-- title:
--   Phi One Val: exists last of pair
-- statement:
--   The Phi One Val construction uses the exists last of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLevelPrimePhiOneEqOneIffColumns.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLevelPrimePhiOneEqOneIffColumns.lean#L19-L22

import Mathlib
import Definitions.hex_37.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColCond
import Definitions.hex_0c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLatticeComponentIntegralFrameCoordsStatement
import Definitions.hex_13.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDenomNotMemOfPrInt
import Definitions.hex_2f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitComponentIntegerResidueZeroIffMemPrimeStatement
import Definitions.hex_ff.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLevelPrimePhiOneEqOneIffColumns
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PhiOneVal
noncomputable section
open GlobalTheory GlobalTheory.PhiOneVal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PhiOneVal.exists_last_of_pair {a : ℕ} (Q : Pair k (Fin a)) : ∃ r : Fin a, r.1 + 1 = a := by sorry
