-- Prove2me | Theorems.hex_dc.hex_d9.Thm_ErdosSimonovits_stability
-- name    : ErdosSimonovits.stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:44.020174+00:00
-- url     : https://prove2.me/theorems/dcd9e63d-6f76-5297-883e-4b620ad50789
-- title:
--   Erdos Simonovits: stability
-- statement:
--   **Erdős–Simonovits stability theorem.** Let `L` be a finite graph that is
--   `(p + 1)`-colourable. For every `ε > 0` there are `δ > 0` and `n₀` such that every graph `G` on
--   `n ≥ n₀` vertices that does not contain `L` and has at least `(1 - 1/p) n² / 2 - δ n²` edges
--   differs from some complete `p`-partite graph on the same vertices in at most `ε n²` edges.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/StabilityGeneral.lean#L98-L188
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/StabilityGeneral.lean#L98-L188

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
public import Definitions.hex_f9.hex_d4.Def_StabilityLib_StabilityGeneral
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits

theorem ErdosSimonovits.stability {β : Type} [Finite β] (L : SimpleGraph β) {p : ℕ} (hp : 0 < p)
    (hL : L.Colorable (p + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W), n₀ ≤ card W →
      ¬ L.IsContained G →
      (1 - 1 / (p : ℝ)) * (card W : ℝ) ^ 2 / 2 - δ * (card W : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ∃ f : W → Fin p,
        ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
          ε * (card W : ℝ) ^ 2 := by sorry
