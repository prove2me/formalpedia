-- Prove2me | Theorems.hex_f5.hex_72.Thm_Formalism_MainNotions_G_CmpJ_PCmpLift_ker_phiC
-- name    : Formalism.MainNotions.G.CmpJ.PCmpLift.ker_phiC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:27:15.690015+00:00
-- url     : https://prove2.me/theorems/f572ea51-278d-5dc7-b8bf-d9da768b2251
-- title:
--   PCmp Lift: ker phi C
-- statement:
--   The PCmp Lift construction uses the ker phi C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypLift.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypLift.lean#L39-L43

import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLift
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLift
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}

theorem Formalism.MainNotions.G.CmpJ.PCmpLift.ker_phiC (S : StepIn M i hi G) (β : S.Ch) (γ0 : GL (Fin (D.R.N i)) D.host.E) : LinearMap.ker (phiC S β γ0) = ⊥ := by sorry
