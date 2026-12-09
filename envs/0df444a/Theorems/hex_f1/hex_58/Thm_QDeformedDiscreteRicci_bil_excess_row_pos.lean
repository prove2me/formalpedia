-- Prove2me | Theorems.hex_f1.hex_58.Thm_QDeformedDiscreteRicci_bil_excess_row_pos
-- name    : QDeformedDiscreteRicci.bil_excess_row_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:05:55.316362+00:00
-- url     : https://prove2.me/theorems/f158c566-cbaf-5b68-9a43-f12b8a57e0d7
-- title:
--   Bil excess row pos: (5) Bil_q(d, e) V_row excess numerator (D - 1)*(E + 1) > 0 for D, E >= 4
-- statement:
--   (5) Bil_q(d, e) V_row excess numerator (D - 1)*(E + 1) > 0 for D, E >= 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.bil_excess_row_pos` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L160-L163

theorem QDeformedDiscreteRicci.bil_excess_row_pos (D E : Int) (hD : 4 ≤ D) (hE : 4 ≤ E) :
    0 < (D - 1) * (E + 1) := by sorry
