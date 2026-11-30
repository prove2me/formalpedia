-- Prove2me | Theorems.hex_ee.hex_da.Thm_Formalism_L2_G_Pend_sum_lin
-- name    : Formalism.L2.G.Pend.sum_lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:47:13.866053+00:00
-- url     : https://prove2.me/theorems/eeda65ec-6699-5d43-9723-4d65674a38bd
-- title:
--   Pend: sum lin
-- statement:
--   The Pend construction uses the sum lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L94-L98

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
variable {K : Type*} [Field K]

theorem Formalism.L2.G.Pend.sum_lin {ι M : Type*} [Fintype ι] [CommRing M] (c : K →+* M) (A B : Matrix ι ι K) (x : ι → M)
    (i : ι) : ∑ y, c (A i y) * ∑ w, c (B y w) * x w = ∑ w, c ((A * B) i w) * x w := by sorry
