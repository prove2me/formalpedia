-- Prove2me | Theorems.hex_ff.hex_c9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_isLatData_id
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isLatData_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:41:14.498067+00:00
-- url     : https://prove2.me/theorems/ffc994bc-4e11-539b-b351-7902b4252236
-- title:
--   Elliptic Fibre Principal Data: is Lat Data id
-- statement:
--   The Elliptic Fibre Principal Data construction uses the is Lat Data id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L184-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L184-L200

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isLatData_id {D D₂ : Datum H} (h₁ : D.p = 1 ∧ D.q = 0) (h₂ : D₂.p = 0 ∧ D₂.q = 1) {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} (hty : IsTypeFn H 1 0 ty) (hP : IsPeriod D ty Pe) :
    IsLatData D D₂ D (p := 1) (q := 0) (fun _ => LinearMap.id) Fin.elim0 (fun _ => 1) Fin.elim0 1 := by sorry
