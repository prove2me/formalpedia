-- Prove2me | Theorems.hex_fb.hex_12.Thm_AdaptiveRefresh_Main_RAMImplementation_halves_after_refresh_length
-- name    : AdaptiveRefresh.Main.RAMImplementation.halves_after_refresh_length
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:21:33.123364+00:00
-- url     : https://prove2.me/theorems/fb12afbb-9559-596d-84c6-b7c1c102ced9
-- title:
--   halves_after_refresh_length
-- statement:
--   After a refresh, the selected edges determine the length of the refreshed vertex's incident list.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.halves_after_refresh_length {b : SampledBases} {G : Graph} {H' H_rem selectedEdges : List ℕ}
    {halves' : ℕ → List ℕ} {w' : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H' halves' w' nm rm) (u : Fin b.n)
    (hperm : H'.Perm (H_rem ++ selectedEdges))
    (hsel_nd : selectedEdges.Nodup)
    (hrem_out : ∀ idx ∈ H_rem,
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)
    (hsel_inc : ∀ idx ∈ selectedEdges, idx < G.length ∧
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) :
    (halves' u.val).length = selectedEdges.length := by sorry
