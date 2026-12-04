-- Prove2me | Theorems.hex_e9.hex_68.Thm_GlobalTheory_CoverFrameMod_frOver_values
-- name    : GlobalTheory.CoverFrameMod.frOver_values
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:25:24.212844+00:00
-- url     : https://prove2.me/theorems/e968723f-22f1-5fcc-84b9-89339022134a
-- title:
--   Cover Frame Mod: fr Over values
-- statement:
--   The Cover Frame Mod construction uses the fr Over values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormGenEqOneOfFrOver.lean#L153-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormGenEqOneOfFrOver.lean#L153-L197

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CabsGenEqOneOfNormPin
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGenEqOneOfFrOver
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_MoveValues_ev_gm
import Theorems.hex_fa.hex_ff.Thm_GlobalTheory_MoveValues_ev_gs
import Theorems.hex_78.hex_f6.Thm_GlobalTheory_MoveValues_mem_iff
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverFrameMod
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.MoveValues (cpt ev mem_iff ev_gs ev_gm)
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}

theorem GlobalTheory.CoverFrameMod.frOver_values (d : DeltaDat Xo c n) [Algebra c.F ℂ] [Algebra d.c₂.F ℂ] (y : FrPt d.Xo₂ d.c₂ ℂ)
    (y' : FrPt Xo c ℂ) (h : FrOver d y y') :
    ∃ (O : Xo.univ.t.PP.L.ι → d.Xo₂.univ.t.PP.L.ι → d.Xo₂.univ.t.G.left.Opens)
      (ω : ∀ i j, Γ(d.Xo₂.univ.t.G.left, O i j)),
      (∀ i j (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), ⊤ ≤ p ⁻¹ᵁ O i j ↔
        (⊤ ≤ (p ≫ d.m.φ) ⁻¹ᵁ Xo.univ.t.PP.L.U i ∧ ⊤ ≤ p ⁻¹ᵁ d.Xo₂.univ.t.PP.L.U j)) ∧
      (∀ i j (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), ⊤ ≤ p ⁻¹ᵁ O i j → valAt' p (O i j) (ω i j) ≠ 0) ∧
      (∀ i j i' j' (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), ⊤ ≤ p ⁻¹ᵁ O i j → ⊤ ≤ p ⁻¹ᵁ O i' j' →
        valAt' p (O i j) (ω i j) *
            valAt' p (d.Xo₂.univ.t.PP.L.U j ⊓ d.Xo₂.univ.t.PP.L.U j') (d.Xo₂.univ.t.PP.L.g j j').val =
          valAt' (p ≫ d.m.φ) (Xo.univ.t.PP.L.U i ⊓ Xo.univ.t.PP.L.U i') (Xo.univ.t.PP.L.g i i').val *
            valAt' p (O i' j') (ω i' j')) ∧
      (∀ i j (x : Sp ℂ ⟶ d.Xo₂.X) (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left), p = x ≫ eSec d.Xo₂.univ.t.G →
        ⊤ ≤ p ⁻¹ᵁ O i j →
        valAt' (x ≫ d.r) ((Xo.univ.t.PP.L.pull (eSec Xo.univ.t.G)).U (fun _ => i))
            (Xo.univ.t.PP.rig.s (fun _ => i)).val =
          valAt' p (O i j) (ω i j) *
            valAt' x ((d.Xo₂.univ.t.PP.L.pull (eSec d.Xo₂.univ.t.G)).U (fun _ => j))
              (d.Xo₂.univ.t.PP.rig.s (fun _ => j)).val) ∧
      ∀ i j (pt : Sp ℂ ⟶ Gx y.x) (pt' : Sp ℂ ⟶ Gx y'.x) (p : Sp ℂ ⟶ d.Xo₂.univ.t.G.left),
        pt ≫ Formalism.L2.PjFree.gxFst y.x = p → pt ≫ Formalism.L2.PjFree.gxSnd y.x = 𝟙 (Sp ℂ) →
        pt' ≫ Formalism.L2.PjFree.gxFst y'.x = p ≫ d.m.φ → pt' ≫ Formalism.L2.PjFree.gxSnd y'.x = 𝟙 (Sp ℂ) →
        ⊤ ≤ p ⁻¹ᵁ O i j →
        valAt' pt' ((PPx y'.x).U (fun _ => i)) (y'.s.f (fun _ => i)) =
          valAt' p (O i j) (ω i j) * valAt' pt ((PPx y.x).U (fun _ => j)) (y.s.f (fun _ => j)) := by sorry
