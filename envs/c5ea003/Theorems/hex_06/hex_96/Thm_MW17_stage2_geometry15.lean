-- Prove2me | Theorems.hex_06.hex_96.Thm_MW17_stage2_geometry15
-- name    : MW17.stage2_geometry15
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T08:32:16.331475+00:00
-- url     : https://prove2.me/theorems/06966ada-acb2-4564-adca-44286fef65bb
-- title:
--   Sections 2 and 5: fifteen path, polygon and visibility interfaces
-- statement:
--   The conjunction of fifteen universally quantified native lattice-path, canonical-polygon and pump-visibility interfaces, with their original hypotheses. Two short generic conjuncts (vertexAt_eq and adjacent_vertexAt) are already in the definition layer because the transparent PumpPolygonData.polygon value uses them. Y_low is a native structure projection. This node bundles fifteen interfaces, not fifteen new proofs; no embedding, Jordan or nonempty premise is added.
-- source:
--   Meunier and Woods (2017), Sections 2 and 5: fifteen path, polygon and visibility interfaces. Literal accepted Lean source 174d2852289347edeba5ae40307cba3e7e2fc072; reviewed interface NodeTypes.lean and exact-byte Stage2 package.

import Definitions.hex_04.hex_78.Def_MW17_Stage2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open Tile Tile.ATAM Tile.Geometry Tile.Blocks MW17 MW17.P2MStage1Draft
open Tile.Geometry.Planar

namespace MW17
theorem stage2_geometry15 :
  (∀ {d : ℕ} (P : LatticePath d) {s : ℕ}, s + 1 < P.vertices.length →
    Adjacent (P.vertexAt s) (P.vertexAt (s + 1))) ∧
  (∀ {d : ℕ} (P : LatticePath d) {s : ℕ}, s + 1 < P.vertices.length →
    (P.vertexAt s, P.vertexAt (s + 1)) ∈ P.bonds) ∧
  (∀ {d : ℕ} (P : LatticePath d) {s : ℕ} (hs : s < P.vertices.length),
    P.vertexAt s = P.vertices[s]) ∧
  (∀ {d : ℕ} (P : LatticePath d) {s t : ℕ},
    s < P.vertices.length → t < P.vertices.length →
    P.vertexAt s = P.vertexAt t → s = t) ∧
  (∀ D : PumpPolygonData, ∀ w ≤ D.K, D.Y + 2 ≤ (D.q w) 1) ∧
  (∀ (D : PumpPolygonData) {t : ℕ}, t < D.j →
    ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
    VisibleFrom (pathObstacles D.P) Tile.Geometry.Planar.south
      (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
    (D.P.vertexAt t) 0 < D.xj →
    ∀ {k : ℕ}, D.j + 1 ≤ k → k + 1 ≤ D.K →
    ∀ {r : ℤ}, HorizontalAt (D.q k, D.q (k + 1)) ((D.P.vertexAt t) 0) r →
    r < (D.P.vertexAt t) 1 →
    ∃ b, D.j + 1 ≤ b ∧ b < k ∧
      HorizontalAt (D.q b, D.q (b + 1)) D.xj ((D.q b) 1) ∧
      D.Y < (D.q b) 1 ∧ (D.q b) 1 < D.yj ∧
      D.polygon.Visits (D.tailPt (4 * (b - (D.j + 1)) + 2)) ∧
      ∀ M < 4 * (b - (D.j + 1)) + 2,
        ¬D.polygon.Visits (D.tailPt M) ∧ D.polygon.vertexParity (D.tailPt M) = 0) ∧
  (∀ (D : PumpPolygonData) (w : ℕ), Adjacent (D.q w) (D.q (w + 1))) ∧
  (∀ (D : PumpPolygonData) {t : ℕ}, t < D.j →
    ((D.P.vertexAt (t + 1)) 0 = (D.P.vertexAt t) 0 + 1 ∧
      (D.P.vertexAt (t + 1)) 1 = (D.P.vertexAt t) 1) →
    VisibleFrom (pathObstacles D.P) Tile.Geometry.Planar.south
      (D.P.vertexAt t) (D.P.vertexAt (t + 1)) →
    (D.P.vertexAt t) 0 < D.xj → ∀ {h : ℤ}, 4 * D.Y < h →
    h < 4 * (D.P.vertexAt t) 1 →
    D.polygon.vertexParity (4 * (D.P.vertexAt t) 0 + 2, h) = 1) ∧
  (∀ (D : PumpPolygonData) {k : ℕ}, D.j + 1 ≤ k → ∀ {c r : ℤ},
    HorizontalAt (D.q k, D.q (k + 1)) c r →
    D.tailPt (4 * (k - (D.j + 1)) + 2) = (4 * c + 2, 4 * r)) ∧
  (∀ (q : ℕ → Position 2) (K : ℕ), ∃ Y : ℤ, ∀ w ≤ K, Y + 2 ≤ (q w) 1) ∧
  (∀ (P : LatticePath 2) (j : ℕ),
    ∃ a ≤ j, ∀ s ≤ j, (P.vertexAt a) 0 ≤ (P.vertexAt s) 0) ∧
  (∀ {P : LatticePath 2} {e : AxisSign} {s : ℕ}, Tile.MW17.SignedAt P e s →
    HorizontalAt (P.vertexAt s, P.vertexAt (s + 1))
      (Tile.MW17.bondColumn P e s) ((P.vertexAt s) 1)) ∧
  (∀ (P : LatticePath 2) {i j : ℕ}, i < j → ∀ {q : ℕ → Position 2},
    (∀ w ≤ j, q w = P.vertexAt w) →
    (∀ w, i ≤ w → q (w + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (q w)) →
    j < P.vertices.length → ∀ w : ℕ, Adjacent (q w) (q (w + 1))) ∧
  (∀ (P : LatticePath 2) (e : AxisSign) {i j : ℕ}, i < j →
    j + 1 < P.vertices.length →
    Tile.MW17.SignedAt P e i → Tile.MW17.SignedAt P e j →
    Tile.MW17.VisibleAt P j →
    ∀ q : ℕ → Position 2, (∀ w ≤ j, q w = P.vertexAt w) →
    (∀ w, i ≤ w → q (w + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (q w)) →
    ∀ {K : ℕ}, j + 1 ≤ K →
    VisibleFrom (Tile.MW17.pumpObstacles q K) Tile.Geometry.Planar.south
      (P.vertexAt i) (P.vertexAt (i + 1)) →
    q j = P.vertexAt j ∧ q (j + 1) = P.vertexAt (j + 1) ∧
      (P.vertexAt j, P.vertexAt (j + 1)) ∈ Tile.MW17.pumpObstacles q K ∧
      VisibleFrom (Tile.MW17.pumpObstacles q K) Tile.Geometry.Planar.south
        (P.vertexAt j) (P.vertexAt (j + 1))) ∧
  (∀ (P : LatticePath 2) (e : AxisSign) {i j : ℕ}, i < j →
    j + 1 < P.vertices.length →
    Tile.MW17.SignedAt P e i → Tile.MW17.SignedAt P e j →
    Tile.MW17.VisibleAt P i → Tile.MW17.VisibleAt P j →
    0 < e.coefficient * ((P.vertexAt j) 0 - (P.vertexAt i) 0) →
    ∀ q : ℕ → Position 2, (∀ w ≤ j, q w = P.vertexAt w) →
    (∀ w, i ≤ w → q (w + (j - i)) =
      Position.translate (P.vertexAt j - P.vertexAt i) (q w)) →
    ∀ {K : ℕ}, j ≤ K →
    (∀ a ≤ K, ∀ b ≤ K, q a = q b → a = b) →
    ∀ {t : ℕ}, t < j → Tile.MW17.SignedAt P e t → Tile.MW17.VisibleAt P t →
    e.coefficient * (P.vertexAt t) 0 < e.coefficient * (P.vertexAt j) 0 →
    VisibleFrom (Tile.MW17.pumpObstacles q K) Tile.Geometry.Planar.south
      (P.vertexAt t) (P.vertexAt (t + 1))) := by sorry
end MW17
