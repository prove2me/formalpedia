-- Prove2me | Definitions.hex_6e.hex_05.Def_AT260939824_AppendedSpliceData
-- name    : AT260939824_AppendedSpliceData
-- status  : Definition
-- author  : @username
-- created : 2026-10-19T03:12:42.965961+00:00
-- url     : https://prove2.me/theorems/6e058a8c-43e0-42a8-bf98-111e3693dcf7
-- title:
--   Splice data from an appended carrier edge
-- statement:
--   Suppose a valid row runs from $x$ to $p$, an allowable edge joins $p$ to $q$, and its appended row is equipped with an endpoint-fixed carry homotopy contained in $S$. Face-chart, edge-length, time-track, and joint-continuity bounds are explicit inputs. The resulting splice record combines the original row with the supplied carry data.
--
--   It is the geometric interface used for continuous motion of the bottom endpoint across one edge.
-- source:
--   Ruijun Wang, Continuous graph homomorphisms of higher dimensional abelian group actions, arXiv:2609.39824v1 (2026), Section(s) 4; https://arxiv.org/abs/2609.39824v1. This item is auxiliary infrastructure of the accompanying formalization, not a claim that each implementation definition is separately numbered in the paper. Original Lean module AbelianTargets/AppendedSpliceData.lean, selected declaration lines 11-42; SHA-256 7aa0df4afdec26ac96468a5874fe526980944480ed3d8a8752d9b236bc9ab10a. Selected spans are from the final generated manifest. The original source snapshot is local; no public repository URL or commit was available.

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_24.hex_50.Def_AT260939824_AppendedEdgeRows
import Definitions.hex_ec.hex_c1.Def_AT260939824_BottomEdgeSplice
import Definitions.hex_fa.hex_47.Def_AT260939824_CanonicalRows
import Definitions.hex_ea.hex_d7.Def_AT260939824_CarrierCellRealization
import Definitions.hex_d8.hex_8c.Def_AT260939824_CarrierFanMoves
import Definitions.hex_67.hex_58.Def_AT260939824_CarrierGeometry
import Definitions.hex_d6.hex_87.Def_AT260939824_CompressedWords
import Definitions.hex_27.hex_47.Def_AT260939824_DigitPathRealization
import Definitions.hex_07.hex_19.Def_AT260939824_EndpointCorrection
import Definitions.hex_d1.hex_d9.Def_AT260939824_FixedRowRealization
import Definitions.hex_bf.hex_36.Def_AT260939824_FixedSlotInterpolation
import Definitions.hex_c6.hex_fc.Def_AT260939824_IntervalCarriers
import Definitions.hex_50.hex_ba.Def_AT260939824_JointCarrierRows
import Definitions.hex_a1.hex_b4.Def_AT260939824_PaddedRowCoordinates
import Definitions.hex_c6.hex_59.Def_AT260939824_Probability
import Definitions.hex_41.hex_a3.Def_AT260939824_RectangleHalfGluing
import Definitions.hex_ad.hex_fe.Def_AT260939824_RelativePathContraction
import Definitions.hex_de.hex_4e.Def_AT260939824_Rounding
import Definitions.hex_eb.hex_61.Def_AT260939824_RowSlotScaling
import Definitions.hex_64.hex_79.Def_AT260939824_RowValidity
import Definitions.hex_fc.hex_de.Def_AT260939824_SupportGeometry
import Definitions.hex_fa.hex_cc.Def_AT260939824_SupportModel
import Definitions.hex_a7.hex_ec.Def_AT260939824_VariableRowFamilies
import Definitions.hex_53.hex_93.Def_AT260939824_WordPathHelpers
import Init
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Path
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval

set_option autoImplicit false

/-! Constructing the complete moving-endpoint data from literal appended edge rows. -/

namespace AbelianTargets.FixedSlots
open scoped NNReal
noncomputable section
variable {V E : Type*} [DecidableEq V] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Face : Finset V → Prop}

def appendedSpliceData (ι : V → E) {S : Set E} {Δ C : ℝ≥0}
    (hc : FaceCharts Face ι S Δ) (hC : ∀ a b, dist (ι a) (ι b) ≤ C)
    (n : ℕ) (x p q : V) (w : List V)
    (hx : w.head? = some x) (hz : w.getLast? = some p) (hv : ValidRow Face w)
    (hf : Face {p,q}) (hlen : w.length ≤ n+1)
    (R T : BasedRow n (ι x) (ι q))
    (hR : R.vertices = listRow ι q (w++[q]))
    (F : R.path.Homotopy T.path) (hFS : ∀ t, F t ∈ S)
    (hFL : ∀ r, LipschitzWith (Δ*(n+1)) (F.eval r))
    (hFJ : ∃ J : ℝ≥0, LipschitzWith J F) :
    BottomSpliceData n (ι x) (ι p) (ι q) S Δ where
  leftRow := listRow ι p w
  carrySource := R
  carryTarget := T
  left_source := listRow_zero ι hx
  left_target := by
    unfold listRow
    rw [list_getD_terminal hz (n+2) (by omega)]
  left_edges := fun j _ => listRow_edges ι hv hz Δ hc.edge_bound j
  seam_edges := by rw [hR]; exact appended_seam_edges ι hc hv hz hf n hlen
  left_charts := by rw [hR]; exact appended_rows_charts ι hc hv hz hf n hlen
  corresponding_bound := by
    rw [hR]
    exact ⟨C,appended_rows_corresponding_bound ι C hC w p q n⟩
  edge_bound := hc.edge_bound p q hf
  edge_chart := by
    obtain ⟨F,hconv,hsub,hm⟩ := hc.chart _ hf
    exact ⟨F,hconv,hsub,hm p (by simp),hm q (by simp)⟩
  carry := F
  carry_mem := hFS
  carry_speed := hFL
  carry_joint := hFJ

end
end AbelianTargets.FixedSlots


