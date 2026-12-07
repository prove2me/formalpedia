-- Prove2me | Theorems.hex_fb.hex_0c.Thm_GlobalTheory_SiegelIsotr_sum_diag_dbl
-- name    : GlobalTheory.SiegelIsotr.sum_diag_dbl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:45.871727+00:00
-- url     : https://prove2.me/theorems/fb0c4581-5e84-59dd-acff-e358e92562d4
-- title:
--   Siegel Isotr: sum diag dbl
-- statement:
--   The Siegel Isotr construction uses the sum diag dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedMatrixPhaseIdentity.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedMatrixPhaseIdentity.lean#L39-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedMatrixPhaseIdentity
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SiegelIsotr
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S)

theorem GlobalTheory.SiegelIsotr.sum_diag_dbl {n : Type} [Fintype n] [DecidableEq n] (N J : Matrix n n S) :
    ∑ j, ∑ l, ((GlobalTheory.WeilM.diagCols n : Matrix (n ⊕ n) n S) * N * (GlobalTheory.WeilM.diagCols n : Matrix (n ⊕ n) n S)ᵀ) j l *
      GlobalTheory.WeilM.dbl J j l = 0 := by sorry
