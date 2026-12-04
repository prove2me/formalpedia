-- Prove2me | Theorems.hex_f6.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBL_gN_top
-- name    : Formalism.FourierDecayAlt.P.PBL.gN_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:09.414854+00:00
-- url     : https://prove2.me/theorems/f6b1d0b9-ba47-5949-9f89-ac2174c03228
-- title:
--   PBL: g N top
-- statement:
--   The PBL construction uses the g N top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDefectNonneg.lean#L80-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDefectNonneg.lean#L80-L129

import Definitions.hex_3c.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtEntryAppendStart
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_a5.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.PBL.gN_top (hVT : Top.VecVTypes) {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq}
    {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
    {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
    (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀)
    (F : ∀ v : Fin S.f, ℝ → B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (v : Fin S.f) (ε : ℝ) (s : ℕ)
    (hs : 2 ≤ s) (t : ℂ) (w : List C.Letter) (P Q : C.LPt) (hP : D.ptSize P + s = S.G.r + 1)
    (hQ : D.ptSize Q + s = S.G.r + 1) :
    KB.gN (setC S p F) v ε (S.G.r + 1) w (P ++ [(s, t)]) (Q ++ [(s, t)]) =
      (omT S s t P : ℂ) * (omT S s t Q : ℂ) * ((1 / (ΓS S (S.G.r + 1) * S.sizeAt v w) : ℝ) : ℂ) *
        ∑ e : Wd.Ix (Fin w.length), ∑ ρ : M.Ty (D.parOf S v),
          (del2 S p v w e ρ : ℂ) * gramH (vecT S p F v ε s t w e ρ) P Q := by sorry
