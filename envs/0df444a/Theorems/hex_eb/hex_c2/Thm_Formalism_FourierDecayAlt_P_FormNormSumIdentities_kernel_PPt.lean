-- Prove2me | Theorems.hex_eb.hex_c2.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_kernel_PPt
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.kernel_PPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:27.509039+00:00
-- url     : https://prove2.me/theorems/ebc2c06b-71da-5fd0-925d-218535591358
-- title:
--   Form Norm Sum Identities: kernel PPt
-- statement:
--   The Form Norm Sum Identities construction uses the kernel PPt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L372-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L372-L401

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.kernel_PPt (hGN : GNSetC) (S : C.HidaSetting E Wp Wq) (p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v)))
    (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ) (n : ℕ) (v : Fin S.f)
    (ε : ℝ) (hg : (0 : ℝ) < (S.g : ℝ)) (b s : ℕ) (hb : 1 ≤ b) (hs : 2 ≤ s) (hi : b + s - 1 ≤ S.G.r)
    (a : List C.Letter) (h : C.LPt) (hh : D.ptSize h = b - 1) (hloc : ∀ y ∈ h, 1 ≤ y.1 ∧ y.2 ≠ 0) (x Dc : ℂ)
    (hx : x ≠ 0) (hD : Dc ≠ 0) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Bf : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Φ : G.Mat (s - 2 + 2) → V) (Kc : Set ℂ)
    (hKc : ∀ j ∈ Finset.insertNone (G.rootSet s Dc), okG (s - 2) Kc (qq S.G.r (S.g : ℝ) b s x Dc j))
    (hsz : D.ptSize (D.toStd S.G.r (S.g : ℝ) 1 h) + (s - 2 + 2) = b + s - 1)
    (hker : ∀ q1 q2, okG (s - 2) Kc q1 → okG (s - 2) Kc q2 →
      D.formLev (p v).T (M.sgn (D.parOf S v) (p v).l0) ⟨b + s - 1, by have e : (D.parOf S v).r = S.G.r := rfl; omega⟩ a
        (KB.slv (p v).T (D.cutF (p v).T.base χ (fun g => PBASM.cutN n g • f v g) ε) (b + s - 1) hi a
          (ptG (D.toStd S.G.r (S.g : ℝ) 1 h) (s - 2) q1) (by rw [ptSize_ptG, hsz]))
        (KB.slv (p v).T (D.cutF (p v).T.base χ (fun g => PBASM.cutN n g • f v g) ε) (b + s - 1) hi a
          (ptG (D.toStd S.G.r (S.g : ℝ) 1 h) (s - 2) q2) (by rw [ptSize_ptG, hsz])) =
      Bf (yG U.betaU (s - 2) Φ q1) (yG U.betaU (s - 2) Φ q2)) :
    ∀ j ∈ Finset.insertNone (G.rootSet s Dc), ∀ l ∈ Finset.insertNone (G.rootSet s Dc),
      KB.gN (PBL.setC S p (PBASM.cutSeq S p f χ n)) v ε (b + s - 1) a (PPt s h x Dc j) (PPt s h x Dc l) =
        Bf (((lamP S v a (b + s - 1) (PPt s h x Dc j) : ℝ) : ℂ) • yG U.betaU (s - 2) Φ (qq S.G.r (S.g : ℝ) b s x Dc j))
          (((lamP S v a (b + s - 1) (PPt s h x Dc l) : ℝ) : ℂ) • yG U.betaU (s - 2) Φ (qq S.G.r (S.g : ℝ) b s x Dc l)) := by sorry
