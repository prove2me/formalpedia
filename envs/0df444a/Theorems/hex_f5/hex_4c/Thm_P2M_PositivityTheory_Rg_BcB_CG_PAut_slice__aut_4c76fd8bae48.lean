-- Prove2me | Theorems.hex_f5.hex_4c.Thm_P2M_PositivityTheory_Rg_BcB_CG_PAut_slice__aut_4c76fd8bae48
-- name    : P2M_PositivityTheory_Rg_BcB_CG_PAut_slice__aut_4c76fd8bae48
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:48:47.285592+00:00
-- url     : https://prove2.me/theorems/f54cddf5-43c3-530b-9a1e-f19eca6acf12
-- title:
--   P2 M Positivity Theory Rg Bc B CG PAut slice  aut 4c76fd8bae48: P2 M Positivity Theory Rg Bc B CG PAut slice  aut 4c76fd8bae48
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG PAut slice  aut 4c76fd8bae48 construction uses the P2 M Positivity Theory Rg Bc B CG PAut slice  aut 4c76fd8bae48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PFinInvMulInfGL.lean#L389-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PFinInvMulInfGL.lean#L389-L414

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_PAut_slice__aut_4c76fd8bae48 (hB : BridgeSt) {ι : Type} {f : ι → H E a b → ℂ}
    {K₁ : Subgroup (GL (Fin a) (Af E))} {K₂ : Subgroup (GL (Fin b) (Af E))}
    {W₁ : Submodule ℂ (Kinf E a → ℂ)} {W₂ : Submodule ℂ (Kinf E b → ℂ)} {χa : InfinitePlace E → Inf a}
    {χb : InfinitePlace E → Inf b} {C N : ℝ} (hK₂ : IsOpen (K₂ : Set (GL (Fin b) (Af E))))
    (hW₂ : FiniteDimensional ℂ W₂) (hL : LeftInv f) (hT : ∀ i, TypeH K₁ K₂ W₁ W₂ (f i))
    (hG : ∀ i x, ‖f i x‖ ≤ C * Real.exp (N * (logSize x.1 + logSize x.2))) (hE : EigAll χa χb f)
    (φ : Sm E b) (i : ι) (m₁ : GA E a) (hφ : φ.1 = fun x => f i (m₁, x)) : IsAutForm φ := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«PAut».«slice₂_aut» := P2M_PositivityTheory_Rg_BcB_CG_PAut_slice__aut_4c76fd8bae48
