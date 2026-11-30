-- Prove2me | Theorems.hex_db.hex_8e.Thm_PositivityTheory_EqVol_fdEqual
-- name    : PositivityTheory.EqVol.fdEqual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:07.364242+00:00
-- url     : https://prove2.me/theorems/db8ebe70-482f-53f5-b179-730f11a84118
-- title:
--   Eq Vol: fd Equal
-- statement:
--   The Eq Vol construction uses the fd Equal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/Master.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/Master.lean#L92-L101

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]

theorem PositivityTheory.EqVol.fdEqual : ∀ (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] (Γ₁ Γ₂ : Subgroup G) [Countable Γ₁] [Countable Γ₂] (s₁ s₂ : Set X), Γ₁.relIndex Γ₂ = Γ₂.relIndex Γ₁ → Γ₁.relIndex Γ₂ ≠ 0 → IsFundamentalDomain Γ₁ s₁ μ → IsFundamentalDomain Γ₂ s₂ μ → μ s₁ = μ s₂ := by sorry
