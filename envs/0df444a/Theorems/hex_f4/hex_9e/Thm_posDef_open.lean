-- Prove2me | Theorems.hex_f4.hex_9e.Thm_posDef_open
-- name    : posDef_open
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:14.942332+00:00
-- url     : https://prove2.me/theorems/f49effab-0aa3-5dd8-a2d9-be90ad422350
-- title:
--   pos Def open: pos Def open
-- statement:
--   Positive definiteness of `qform A` is an open condition on `A`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2049-L2084
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2049-L2084

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem posDef_open {m : ℕ} (A : Fin m → Fin m → ℂ) (hA : ∀ c : Fin m → ℂ, c ≠ 0 → 0 < qform A c) :
    ∃ η > 0, ∀ B : Fin m → Fin m → ℂ, (∀ i j, ‖B i j - A i j‖ < η) →
      ∀ c : Fin m → ℂ, c ≠ 0 → 0 < qform B c := by sorry
