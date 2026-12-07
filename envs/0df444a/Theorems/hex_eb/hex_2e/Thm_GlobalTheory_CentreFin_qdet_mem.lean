-- Prove2me | Theorems.hex_eb.hex_2e.Thm_GlobalTheory_CentreFin_qdet_mem
-- name    : GlobalTheory.CentreFin.qdet_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:10:33.585974+00:00
-- url     : https://prove2.me/theorems/eb2ee259-6c47-58bf-9853-ab6cff3edc9f
-- title:
--   Centre Fin: qdet mem
-- statement:
--   The Centre Fin construction uses the qdet mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFiniteIdem.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFiniteIdem.lean#L21-L30

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_98.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutPMulCutP
import Definitions.hex_87.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionTwistBounded
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
import Definitions.hex_d5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMem
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialProductCoeffsCentral
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftedCapelliDeterminantSubleadingCoeffTraceStatement
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.TorFin Formalism.REAL
open GlobalTheory GlobalTheory.CentreFin
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CentreFin.qdet_mem {k : ℕ} {E : Fin k → Fin k → A} {S : Subalgebra ℂ A} (h : ∀ a b, E a b ∈ S) (u : ℂ) : qdet E u ∈ S := by sorry
