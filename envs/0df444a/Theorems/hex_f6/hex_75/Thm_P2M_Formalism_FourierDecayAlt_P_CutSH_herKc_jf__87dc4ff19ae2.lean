-- Prove2me | Theorems.hex_f6.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_CutSH_herKc_jf__87dc4ff19ae2
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSH_herKc_jf__87dc4ff19ae2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:05:49.305751+00:00
-- url     : https://prove2.me/theorems/f67597b2-8d9c-5353-b89d-df32e91cf5d2
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SH her Kc jf  87dc4ff19ae2: P2 M Formalism Fourier Decay Alt P Cut SH her Kc jf  87dc4ff19ae2
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SH her Kc jf  87dc4ff19ae2 construction uses the P2 M Formalism Fourier Decay Alt P Cut SH her Kc jf  87dc4ff19ae2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L177-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L177-L182

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_6b.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointCoordinates
import Definitions.hex_dd.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {T : D.LevTower P.k P.r Wp Wq} {j : ℕ} {hj : j + 1 ≤ P.r}

theorem P2M_Formalism_FourierDecayAlt_P_CutSH_herKc_jf__87dc4ff19ae2 {S : Type} [Fintype S] [DecidableEq S] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
    {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)}
    {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ}
    {D : B.RealPlaceData P.k P.r Wp Wq} (F : Mx P.k P.r → (Wq →L[ℂ] Wp)) (hF : JFOKCpt P z z' F)
    (Φ : RadSp P.k P.r z z' π π') (hΦ : IsRadJF P z z' π π' D F Φ) : Φ ∈ herKc S P z z' π π' L st l0 D 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSH».«herKc_jf'» := P2M_Formalism_FourierDecayAlt_P_CutSH_herKc_jf__87dc4ff19ae2
