-- Prove2me | Theorems.hex_e2.hex_49.Thm_Formalism_MainNotions_S_linkS_all
-- name    : Formalism.MainNotions.S.linkS_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:42:08.414792+00:00
-- url     : https://prove2.me/theorems/e249f4b1-f650-55c0-92a5-aeec2ebc9656
-- title:
--   S: link S all
-- statement:
--   The S construction uses the link S all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L1946-L2015
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L1946-L2015

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.S.linkS_all
    (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
    (Gv : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Cnt.GaugeVol (Fm.D x i)) (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' Cw)
    (Zl : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocalSplitGroups.TermLocs (Fm.D x i) (At x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) (Vm : ∀ k r, ValMap k r) (Gm : HereditaryPositivity.GM)
    (ca : AdmissibleBoundsFromSource.AdmC) (a : UniformConstantsAndStatements.AdmC) (n0 : ℕ) (Ca : ℝ) (Cq : ℝ) (C3 : ℝ) (C3' : ℝ) (C4 : ℝ) (settingGapConstant : ℝ) (Cres : ℝ)
    (A : ℝ) (Cb : ℝ) (C : ℝ) (c7 : ℝ) (cb7 : ℝ) (Cβ : ℝ) (Cf : ℝ) (hilbertNinetyConstant : ℝ) (CB : ℝ) (Co : ℝ) (Cd : ℝ) (Cs : ℝ)
    (Cg₁ : ℝ) (Cg₂ : ℝ) (cD : ℝ) (C₁ : ℝ) (CL : ℝ) (Ca1 : ℝ) (Cv : ℝ) (K1 : ℝ) (K2 : ℝ) (E₀ : ℝ) (Eg : ℝ) (E₁ : ℝ)
    (E₂ : ℝ) (E₃ : ℝ) (Gg : ℝ) (GI : ℝ) (K0 : ℝ) (KA : ℝ) (Bq : ℝ) (B1 : ℝ) (B2 : ℝ) (Bgf : ℝ) (Bf : ℝ) (Ss : ℝ)
    (C₃ : ℝ)
    (C0 : ℝ) (h1 : 1 ≤ C0) (hL : AllLarge Fm ca C settingGapConstant)
    (H : AllHyp Fm At Gv Cw Y Zl cN Vm Gm ca a n0 Ca Cq C3 C3' C4 settingGapConstant Cres A Cb C c7 cb7 Cβ Cf hilbertNinetyConstant CB Co Cd Cs Cg₁ Cg₂ cD C₁ CL Ca1 Cv K1 K2 E₀ Eg E₁ E₂ E₃ Gg GI K0 KA Bq B1 B2 Bgf Bf Ss C₃ C0 h1)
    (iTu : TuSize Fm) : LinkS Fm C0 := by sorry
