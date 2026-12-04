-- Prove2me | Theorems.hex_fa.hex_32.Thm_P2M_Formalism_L2_SG_Pf_RMeasP_isHaarOn_smul__1ba1d01868e3
-- name    : P2M_Formalism_L2_SG_Pf_RMeasP_isHaarOn_smul__1ba1d01868e3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:31.618587+00:00
-- url     : https://prove2.me/theorems/fa329033-ab58-5396-8df6-2d3aeea5d557
-- title:
--   P2 M Formalism L2 SG Pf RMeas P is Haar On smul  1ba1d01868e3: P2 M Formalism L2 SG Pf RMeas P is Haar On smul  1ba1d01868e3
-- statement:
--   The P2 M Formalism L2 SG Pf RMeas P is Haar On smul  1ba1d01868e3 construction uses the P2 M Formalism L2 SG Pf RMeas P is Haar On smul  1ba1d01868e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RMeasP.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RMeasP.lean#L24-L43

import Mathlib
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_39.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RMeasP
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RMeasP

theorem P2M_Formalism_L2_SG_Pf_RMeasP_isHaarOn_smul__1ba1d01868e3 {k r : ℕ} {S : Set (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)} {μ : Measure (Mt k r)}
    (h : Formalism.MainNotions.S.IsHaarOn S μ) {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) : Formalism.MainNotions.S.IsHaarOn S (c • μ) := by sorry

alias «Formalism».«L2».«SG».«Pf».«RMeasP».«isHaarOn_smul'» := P2M_Formalism_L2_SG_Pf_RMeasP_isHaarOn_smul__1ba1d01868e3
