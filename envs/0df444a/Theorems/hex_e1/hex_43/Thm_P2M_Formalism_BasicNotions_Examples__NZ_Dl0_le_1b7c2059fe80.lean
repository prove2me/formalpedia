-- Prove2me | Theorems.hex_e1.hex_43.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Dl0_le_1b7c2059fe80
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_Dl0_le_1b7c2059fe80
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:57:18.571176+00:00
-- url     : https://prove2.me/theorems/e14380a0-4ec0-5e53-8b29-ecde6f4ec0eb
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Dl0 le 1b7c2059fe80: P2 M Formalism Basic Notions Examples  NZ Dl0 le 1b7c2059fe80
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Dl0 le 1b7c2059fe80 construction uses the P2 M Formalism Basic Notions Examples  NZ Dl0 le 1b7c2059fe80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevC.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevC.lean#L19-L38

import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] [CharZero Kf]

theorem P2M_Formalism_BasicNotions_Examples__NZ_Dl0_le_1b7c2059fe80 (m : ℕ) (lam : Fin (m + 1) → ℤ) (Λ : Submodule O (Fin (m + 1) → Kf)) (hΛ : IsLattice O Λ) :
    Dl0 O m lam Λ ≤ (dualWeyl Kf (m + 1) (m + 1) (nuOf lam)).restrictScalars O := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«Dl0_le» := P2M_Formalism_BasicNotions_Examples__NZ_Dl0_le_1b7c2059fe80
