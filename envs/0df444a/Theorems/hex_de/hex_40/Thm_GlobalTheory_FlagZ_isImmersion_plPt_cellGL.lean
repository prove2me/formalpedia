-- Prove2me | Theorems.hex_de.hex_40.Thm_GlobalTheory_FlagZ_isImmersion_plPt_cellGL
-- name    : GlobalTheory.FlagZ.isImmersion_plPt_cellGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:05:56.843772+00:00
-- url     : https://prove2.me/theorems/de400e0a-a04a-51ca-9ad1-252f01c46a3c
-- title:
--   Flag Z: is Immersion pl Pt cell GL
-- statement:
--   The Flag Z construction uses the is Immersion pl Pt cell GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellPointImmersion.lean#L115-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellPointImmersion.lean#L115-L139

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
variable {ι κ : Type} (a : κ → ι) (l : κ → Fin (N + 1))

theorem GlobalTheory.FlagZ.isImmersion_plPt_cellGL : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1))
    (w : ι → Equiv.Perm (Fin N)), IsImmersion (plPt a l (cellGL a l w)) := by sorry
