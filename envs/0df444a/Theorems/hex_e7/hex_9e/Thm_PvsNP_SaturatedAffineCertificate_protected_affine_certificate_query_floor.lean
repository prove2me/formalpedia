-- Prove2me | Theorems.hex_e7.hex_9e.Thm_PvsNP_SaturatedAffineCertificate_protected_affine_certificate_query_floor
-- name    : PvsNP.SaturatedAffineCertificate.protected_affine_certificate_query_floor
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T07:12:00.616729+00:00
-- url     : https://prove2.me/theorems/e79eb896-d843-419a-ac8d-a9fe899ed276
-- title:
--   A unique cofactor extension requires a full affine acceptance certificate outside the cofactor
-- statement:
--   Fix a binary table, a protected set of coordinates, and a transcript of q binary linear queries. If any table matching those answers is accepted, and the given table is the unique accepted table with its values on the protected set, then q is at least the number of coordinates outside the protected set.
-- source:
--   The affine acceptance certificate lower bound for a repeated saturated cofactor in exact circuit minimization.

import Mathlib

set_option autoImplicit false

theorem PvsNP.SaturatedAffineCertificate.protected_affine_certificate_query_floor {Address : Type}
    [Fintype Address] [DecidableEq Address]
    (fixedCells : Finset Address) (base : Address → ZMod 2)
    (accepted : (Address → ZMod 2) → Prop) (q : ℕ)
    (answers : (Address → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2))
    (leaf : ∀ word, answers word = answers base → accepted word)
    (unique : ∀ word, accepted word → (∀ i ∈ fixedCells, word i = base i) → word = base) :
    Fintype.card Address ≤ fixedCells.card + q := by sorry
