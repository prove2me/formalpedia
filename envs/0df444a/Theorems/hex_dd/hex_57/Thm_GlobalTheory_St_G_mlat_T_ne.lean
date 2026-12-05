-- Prove2me | Theorems.hex_dd.hex_57.Thm_GlobalTheory_St_G_mlat_T_ne
-- name    : GlobalTheory.St.G.mlat_T_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:19:56.258277+00:00
-- url     : https://prove2.me/theorems/dd57c123-56a5-58b3-9629-aecbcfb7d317
-- title:
--   G: mlat T ne
-- statement:
--   The G construction uses the mlat T ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedColumnLatticeHasLevelAndDualGenerator.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedColumnLatticeHasLevelAndDualGenerator.lean#L27-L28

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_fe.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFactsStatement
import Definitions.hex_ef.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalHyperbolicFrameAnisotropicMemSpanTransStatement
import Definitions.hex_93.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDualVectorNormInvNotMemLocalStatement
import Definitions.hex_69.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGenerator
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word} {wt : (VS D).V ≃ₗ[D.host.E] (VS D).V}

theorem GlobalTheory.St.G.mlat_T_ne : (((D.mem u).A.T : ℕ) : D.host.E) ≠ 0 := by sorry
