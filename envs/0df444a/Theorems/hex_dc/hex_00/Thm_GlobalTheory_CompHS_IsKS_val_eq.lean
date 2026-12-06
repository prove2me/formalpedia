-- Prove2me | Theorems.hex_dc.hex_00.Thm_GlobalTheory_CompHS_IsKS_val_eq
-- name    : GlobalTheory.CompHS.IsKS.val_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:55:05.861077+00:00
-- url     : https://prove2.me/theorems/dc0053eb-98d4-59b2-b54d-6cef3a6d9ce5
-- title:
--   Is KS: val eq
-- statement:
--   The Is KS construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyCuspFrame.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyCuspFrame.lean#L50-L61

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_03.hex_a2.Thm_GlobalTheory_FlagMod_FlagCover_val_eq
import Theorems.hex_60.hex_11.Thm_GlobalTheory_FlagTan_IsDef_val_eq
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y) (Z : Comp Xo c)
variable {X Z} (M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw))

theorem GlobalTheory.CompHS.IsKS.val_eq {ω ω' : H0 M.str (LB.div M.K.bundle ((L₀ X Z (FlagTan.kap Dw)).pull M.σ)) M.off} (h : IsKS M ω)
    (h' : IsKS M ω') {K : Type} [Field K] [Algebra c.F K] {P Q : FrPt Xo c K} {t : Ix Dw → Kˣ}
    {v : TIx Dw (psiSet H) → FrPt Xo c (DualNumber K)} {z : Sp K ⟶ M.X}
    {zv : TIx Dw (psiSet H) → (Sp (DualNumber K) ⟶ M.X)} {i : M.K.bundle.ι} {k : X.F.J} {O : M.X.Opens}
    (hO : O ≤ M.K.bundle.U i) {g : Fin (dimFlag Dw) → Γ(M.X, O)} (hz : ⊤ ≤ z ⁻¹ᵁ O) {hzv : ∀ b, ⊤ ≤ zv b ⁻¹ᵁ O}
    {hk : ⊤ ≤ (z ≫ toFlag M) ⁻¹ᵁ X.F.U k} (ho : ⊤ ≤ z ⁻¹ᵁ M.off) (hi) (hQ : X.F.ChartFr k (z ≫ toFlag M) hk Q)
    (ht : FrBor t Q P) (hv : IsTanFrame (psiSet H) P v) (hl : ∀ b, zv b ≫ toFlag M = X.ptY (v b))
    (hd : (Matrix.of fun a b => (evalPt (zv (tanOrd Dw b)) O (hzv _) (g a)).snd).det ≠ 0) :
    H0.val (B := LB.div M.K.bundle ((L₀ X Z (FlagTan.kap Dw)).pull M.σ)) z (i, flagIdx M _ k) ho hi ω =
      H0.val (B := LB.div M.K.bundle ((L₀ X Z (FlagTan.kap Dw)).pull M.σ)) z (i, flagIdx M _ k) ho hi ω' := by sorry
