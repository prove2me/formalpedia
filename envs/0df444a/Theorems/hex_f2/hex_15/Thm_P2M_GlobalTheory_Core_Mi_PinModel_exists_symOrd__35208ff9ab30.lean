-- Prove2me | Theorems.hex_f2.hex_15.Thm_P2M_GlobalTheory_Core_Mi_PinModel_exists_symOrd__35208ff9ab30
-- name    : P2M_GlobalTheory_Core_Mi_PinModel_exists_symOrd__35208ff9ab30
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:38:02.012314+00:00
-- url     : https://prove2.me/theorems/f21594ec-8fe6-5d4b-972b-e27b122af51b
-- title:
--   P2 M Global Theory Core Mi Pin Model exists sym Ord  35208ff9ab30: P2 M Global Theory Core Mi Pin Model exists sym Ord  35208ff9ab30
-- statement:
--   The P2 M Global Theory Core Mi Pin Model exists sym Ord  35208ff9ab30 construction uses the P2 M Global Theory Core Mi Pin Model exists sym Ord  35208ff9ab30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsTransportAdelicCorrection.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsTransportAdelicCorrection.lean#L31-L42

import Mathlib
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.PinModel
variable {D : D7} {u : D.what₂.Word}

theorem P2M_GlobalTheory_Core_Mi_PinModel_exists_symOrd__35208ff9ab30 {r : ℕ} (ρ k : ℕ) (h : ρ + k ≤ r) : ∃ π : Equiv.Perm (Fin r), IsSymOrd ρ k π := by sorry

alias «GlobalTheory».«Core».«Mi».«PinModel».«exists_symOrd'» := P2M_GlobalTheory_Core_Mi_PinModel_exists_symOrd__35208ff9ab30
