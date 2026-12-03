-- Prove2me | Theorems.hex_fe.hex_90.Thm_Formalism_L2_Col_Deco_Ok_f_sum_dualBasis
-- name    : Formalism.L2.Col.Deco.Ok.f_sum_dualBasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:25.650372+00:00
-- url     : https://prove2.me/theorems/fe90ee71-de02-532a-80ec-83aa5e95bbff
-- title:
--   Ok: f sum dual Basis
-- statement:
--   The Ok construction uses the f sum dual Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L2166-L2188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L2166-L2188

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.Deco.Ok.f_sum_dualBasis {d : Deco E n ST SG} (hd : d.Ok) {e : ST → Sp E n}
    (h1 : ∀ P, e P ∈ d.N) (h2 : ∀ P, d.f P (e P) = 1) (h3 : ∀ P Q, Q ≠ P → d.f Q (e P) = 0)
    (c : ST → 𝓞 E) (Q : ST) :
    d.f Q (∑ P, c P • e P) = Ideal.Quotient.mk Q.1.asIdeal (c Q) := by sorry
