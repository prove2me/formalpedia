-- Prove2me | Theorems.hex_f8.hex_c2.Thm_GlobalTheory_TwV_Model_xiPt_rep
-- name    : GlobalTheory.TwV.Model.xiPt_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T17:02:37.44205+00:00
-- url     : https://prove2.me/theorems/f8c224d2-cca4-5cd8-91ca-d3649f53217f
-- title:
--   Model: xi Pt rep
-- statement:
--   The Model construction uses the xi Pt rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ChartBaseRepresentativePenultimateStep.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ChartBaseRepresentativePenultimateStep.lean#L150-L163

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Model
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt} {a : 𝓞 D.host.E}

theorem GlobalTheory.TwV.Model.xiPt_rep (H : AdTie A dtU a) (i : ℕ) (hi : i + 1 ≤ D.R.m) (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1))
    (z : HomE t.X.E (D.R.N i) (D.R.N (i + 1))) :
    t.seam.σ₀ (xiPt A i hi ((St i _).chOf c) ((St (i + 1) hi).chOf c') (A.pt i (Nat.le_of_succ_le hi) c) (A.pt (i + 1) hi c') z) =
      (t.rd u μ).Xi i c c' z := by sorry
