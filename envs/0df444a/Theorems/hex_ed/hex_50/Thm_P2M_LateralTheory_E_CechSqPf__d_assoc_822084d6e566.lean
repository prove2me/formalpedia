-- Prove2me | Theorems.hex_ed.hex_50.Thm_P2M_LateralTheory_E_CechSqPf__d_assoc_822084d6e566
-- name    : P2M_LateralTheory_E_CechSqPf__d_assoc_822084d6e566
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:22:10.743707+00:00
-- url     : https://prove2.me/theorems/ed50841b-ce4f-5cdd-8523-918e78ae2dba
-- title:
--   P2 M Lateral Theory E Cech Sq Pf  d assoc 822084d6e566: P2 M Lateral Theory E Cech Sq Pf  d assoc 822084d6e566
-- statement:
--   The P2 M Lateral Theory E Cech Sq Pf  d assoc 822084d6e566 construction uses the P2 M Lateral Theory E Cech Sq Pf  d assoc 822084d6e566 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralSurjectiveRingCechAugmentationEtaleEqv.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralSurjectiveRingCechAugmentationEtaleEqv.lean#L145-L147

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf
variable {C D : CommRingCat.{0}} (g : C ⟶ D) {J : Type} [HasWidePushout C (fun _ : J => D) (fun _ => g)]

theorem P2M_LateralTheory_E_CechSqPf__d_assoc_822084d6e566 (j : J) {X Y : CommRingCat.{0}} (f : C ⟶ X) (fs : J → (D ⟶ X)) (w : ∀ j, g ≫ fs j = f) (h : X ⟶ Y) :
    WidePushout.ι (fun _ : J => g) j ≫ WidePushout.desc f fs w ≫ h = fs j ≫ h := by sorry

alias «LateralTheory».«E».«CechSqPf».«ιd_assoc» := P2M_LateralTheory_E_CechSqPf__d_assoc_822084d6e566
