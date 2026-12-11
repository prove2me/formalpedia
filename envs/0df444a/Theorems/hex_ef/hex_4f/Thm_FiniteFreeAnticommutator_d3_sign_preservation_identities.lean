-- Prove2me | Theorems.hex_ef.hex_4f.Thm_FiniteFreeAnticommutator_d3_sign_preservation_identities
-- name    : FiniteFreeAnticommutator.d3_sign_preservation_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:35:36.975874+00:00
-- url     : https://prove2.me/theorems/ef4f9287-b2df-5634-acc3-998ca30289f6
-- title:
--   D3 sign preservation identities: Theorem 3.1(b) — Step 3 (Exact Sign-Preservation Identities for `ta v + u w`)
-- statement:
--   Theorem 3.1(b) — Step 3 (Exact Sign-Preservation Identities for `ta v + u w`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d3_sign_preservation_identities` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L178-L185

theorem FiniteFreeAnticommutator.d3_sign_preservation_identities (ta u v w : Int) :
    let z := (1 - u * u) * w - v * (ta * u - 1)
    let D := v * v * ((ta - u) * (ta - u)) - (ta * ta - 1) * (1 - u * u)
    (1 - u * u) * (ta * v + u * w) = v * (ta - u) + u * z ∧
    v * v * ((ta - u) * (ta - u)) - u * u * D =
      (1 - u * u) * (v * v * ((ta - u) * (ta - u)) + u * u * (ta * ta - 1)) := by sorry
