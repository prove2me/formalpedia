-- Prove2me | Theorems.hex_e9.hex_48.Thm_GlobalTheory_TorsionFormCompare_finitePart_of_isFinitePart
-- name    : GlobalTheory.TorsionFormCompare.finitePart_of_isFinitePart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:16.305248+00:00
-- url     : https://prove2.me/theorems/e948cc4e-8817-5208-91b8-2100015a2708
-- title:
--   Torsion Form Compare: finite Part of is Finite Part
-- statement:
--   The Torsion Form Compare construction uses the finite Part of is Finite Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinitePartOfIsFinitePart.lean#L171-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FinitePartOfIsFinitePart.lean#L171-L226

import Mathlib
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartOfIsFinitePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionFormCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.KernelNoTorsion IsLocalRing
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {t : SAB H (Sp R)}

theorem GlobalTheory.TorsionFormCompare.finitePart_of_isFinitePart [IsNoetherianRing R] [IsLocalRing R] (hc : IsAdicComplete (maximalIdeal R) R)
    (P : PELUnif (maximalIdeal R) t) {k : ℕ} {N : Over (Sp R)} {g₀ : GtPt P.D.toPre N} {x₀ : N ⟶ t.G}
    (hN : FlatIsoUnitGenerator.IsFinitePart P.U.toUnifPre k N g₀ x₀) :
    ∃ φ : FlatTorsionIsomorphism.FinitePart P k, ∀ (T : Over (Sp R)) (g : FlatTorsionIsomorphism.GtTors P.D.toPre k T),
      ∃ h : T ⟶ N, GtPt.IsPull h.left g₀ g.g ∧ φ.h T g = h ≫ x₀ := by sorry
