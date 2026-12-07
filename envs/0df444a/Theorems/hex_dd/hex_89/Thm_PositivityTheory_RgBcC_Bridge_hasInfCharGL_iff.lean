-- Prove2me | Theorems.hex_dd.hex_89.Thm_PositivityTheory_RgBcC_Bridge_hasInfCharGL_iff
-- name    : PositivityTheory.RgBcC.Bridge.hasInfCharGL_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:41:18.688027+00:00
-- url     : https://prove2.me/theorems/dd89da20-7f34-508d-aadf-508a4d6cfba7
-- title:
--   Bridge: has Inf Char GL iff
-- statement:
--   The Bridge construction uses the has Inf Char GL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/HasInfCharGLIff.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/HasInfCharGLIff.lean#L14-L30

import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
import Definitions.hex_5d.hex_02.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CapEqQdet
import Definitions.hex_ae.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementsActByGelfandValuesStatement
import Definitions.hex_0e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_HasInfCharGLIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.RgBcC.Bridge.hasInfCharGL_iff (V : Submodule ℂ (Sm E a)) (τ : E →+* ℂ) (χ' : Fin a → ℂ) :
    HasInfCharGL V τ (Multiset.map χ' Finset.univ.val) ↔
      ∀ φ ∈ V, ∀ k, Formalism.REAL.etr (Eop τ) k φ = GlobalTheory.Dec.gelfVal χ' k • φ := by sorry
