-- Prove2me | Theorems.hex_e7.hex_1e.Thm_Formalism_L2_KerInert_MMOnb_span_bq
-- name    : Formalism.L2.KerInert.MMOnb.span_bq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:45.403208+00:00
-- url     : https://prove2.me/theorems/e71e8b8f-b5dd-5c95-a143-bb1919383897
-- title:
--   MMOnb: span bq
-- statement:
--   The MMOnb construction uses the span bq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L311-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L311-L366

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}

theorem Formalism.L2.KerInert.MMOnb.span_bq {m : ℕ} (p : ℕ) (e : Fin m → Matrix (Fin 1) (Fin 1) D.host.E) (n dn : Fin m → ℕ)
    (Q : Fin m → Matrix (Fin 4) (Fin 4) ℤ) (hn0 : ∀ i, n i ≠ 0)
    (hQc : ∀ i j j', ∑ k, Q i k j * Q i k j' = ((n i * dn i : ℕ) : ℤ) * if j = j' then 1 else 0)
    (hdcop : ∀ i, Nat.Coprime (dn i) p)
    (he : ∀ y ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1), ∃ s : ℕ, Nat.Coprime s p ∧
      ∃ c : Fin m → 𝓞 D.host.K, (s : D.host.E) • y = ∑ i, (((c i : D.host.K) : D.host.E)) • e i)
    (y : Matrix (Fin 2) (Fin 2) D.host.E) (hy : y ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2)) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : Fin m × Fin 4 → 𝓞 D.host.K,
      (s : D.host.E) • y = ∑ ik, (((c ik : D.host.K) : D.host.E)) • bq e n Q ik := by sorry
