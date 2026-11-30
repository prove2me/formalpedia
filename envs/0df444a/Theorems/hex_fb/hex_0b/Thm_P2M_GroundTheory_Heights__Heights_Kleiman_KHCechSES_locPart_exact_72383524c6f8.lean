-- Prove2me | Theorems.hex_fb.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_exact_72383524c6f8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_exact_72383524c6f8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:29:47.320611+00:00
-- url     : https://prove2.me/theorems/fb0bdf53-cd20-553c-be6f-54820ef8e301
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part exact 72383524c6f8: P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part exact 72383524c6f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part exact 72383524c6f8 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech SES loc Part exact 72383524c6f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L142-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechSES.lean#L142-L168

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M' M M'' : Type} [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
  [IsScalarTower S (MRingOver S ι) M'] [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
  [IsScalarTower S (MRingOver S ι) M'']
  {𝓜' : (K → ℤ) → Submodule S M'} {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
  {g : M' →ₗ[MRingOver S ι] M} {h : M →ₗ[MRingOver S ι] M''}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_exact_72383524c6f8 (h𝓜' : KH.IsMGraded S ι 𝓜') (h𝓜 : KH.IsMGraded S ι 𝓜)
    (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g) (hinj : Function.Injective g)
    (hex : LinearMap.range g = LinearMap.ker h) {I : ∀ k, Finset (ι k)} {c : K → ℤ}
    {x : LocalizedModule (KH.cellMon S I) M} (hx : x ∈ KH.locPart ι 𝓜 (KH.cellMon S I) c)
    (h0 : KHTheoremS.lmap _ h x = 0) :
    ∃ y ∈ KH.locPart ι 𝓜' (KH.cellMon S I) c, KHTheoremS.lmap _ g y = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechSES».«locPart_exact» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_locPart_exact_72383524c6f8
