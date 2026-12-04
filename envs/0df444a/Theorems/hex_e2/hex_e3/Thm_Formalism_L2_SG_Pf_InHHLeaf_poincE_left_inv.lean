-- Prove2me | Theorems.hex_e2.hex_e3.Thm_Formalism_L2_SG_Pf_InHHLeaf_poincE_left_inv
-- name    : Formalism.L2.SG.Pf.InHHLeaf.poincE_left_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:01:04.562481+00:00
-- url     : https://prove2.me/theorems/e2e3539b-062f-5de9-88ff-5f45a11ac45b
-- title:
--   In HHLeaf: poinc E left inv
-- statement:
--   The In HHLeaf construction uses the poinc E left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHLeaf.lean#L208-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHLeaf.lean#L208-L244

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D)
open Formalism.L2.SG.Pf.InHHLeaf
open MeasureTheory Set Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G}

theorem Formalism.L2.SG.Pf.InHHLeaf.poincE_left_inv (S : Subgroup G) (Dt : Set G) (hD : FoldBound.IsRightTransversal Γ S Dt)
    (f : G → ℝ≥0∞) (hinv : ∀ s ∈ S, ∀ y, f (s * y) = f y) (γ : G) (hγ : γ ∈ Γ) (x : G) :
    ∑' δ : Dt, f ((δ : G) * (γ * x)) = ∑' δ : Dt, f ((δ : G) * x) := by sorry
