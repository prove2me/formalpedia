-- Prove2me | Theorems.hex_e0.hex_c7.Thm_P2M_GlobalTheory_ArcPull_pullArc_D__50789fbfa489
-- name    : P2M_GlobalTheory_ArcPull_pullArc_D__50789fbfa489
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:34.40714+00:00
-- url     : https://prove2.me/theorems/e0c7518b-a791-5e9e-be2e-3a69f53938c8
-- title:
--   P2 M Global Theory Arc Pull pull Arc D  50789fbfa489: P2 M Global Theory Arc Pull pull Arc D  50789fbfa489
-- statement:
--   The P2 M Global Theory Arc Pull pull Arc D  50789fbfa489 construction uses the P2 M Global Theory Arc Pull pull Arc D  50789fbfa489 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsPullQk.lean#L152-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsPullQk.lean#L152-L152

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open NumberField GlobalTheory.TorusExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' O'' : Type} [CommRing O'] [IsDomain O']
  [CommRing O''] [IsDomain O''] {b : O →+* O'}
variable (hG : GlobalFnsSt) {f : O' →+* O''} (hf : Function.Injective f) (a : ArcIn D l β O' b) {D' : DegPre O''}
  (hD : IsPullDeg f a.D₀ D')

theorem P2M_GlobalTheory_ArcPull_pullArc_D__50789fbfa489 : (pullArc hG hf a hD).D₀ = D' := by sorry

alias «GlobalTheory».«ArcPull».«pullArc_D₀» := P2M_GlobalTheory_ArcPull_pullArc_D__50789fbfa489
