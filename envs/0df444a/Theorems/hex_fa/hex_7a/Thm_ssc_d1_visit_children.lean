-- Prove2me | Theorems.hex_fa.hex_7a.Thm_ssc_d1_visit_children
-- name    : ssc_d1_visit_children
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:36.667883+00:00
-- url     : https://prove2.me/theorems/fa7af997-75b8-594b-849b-f7c070db7e61
-- title:
--   The weighted child identity computed by the depth-first traversal
-- statement:
--   For any ordering of the modes, the algebraic parent value equals the result of visiting affordable tuples depth first and adding the product of their child evaluations at each leaf.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.6, streamed recursion identity. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Definitions.hex_d6.hex_39.Def_SscModeEnumeration

theorem ssc_d1_visit_children {R : Type} [CommSemiring R] {r n : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (P : Ssc.D1.Rows (R := R) b m) (L : Ssc.D1.SourceForms (R := R) b m)
    (tier : ∀ t s, Fin (m t s) → ℕ) (order : Fin n ≃ Σ t, Ssc.D1.Incoming m t)
    (p : ℕ) (hp : 0 < p) (precision : (2:R)^p = 0) :
    let w := fun t s z => tier t s z+1
    let ts := List.ofFn (fun i => tier (order i).1 (order i).2.1 (order i).2.2)
    Ssc.D1.groupsValue P (fun t s z v => (2:R)^(w t s z)*L t s z v) =
      Ssc.D1.visitExponents (fun acc xs =>
        let code := Ssc.D1.readModeWord p order xs
        acc + (2:R)^(Ssc.D1.codeWeight w code) * Finset.univ.prod (Ssc.D1.codedChild P L code))
        ts (p-1) [] 0 := by sorry
