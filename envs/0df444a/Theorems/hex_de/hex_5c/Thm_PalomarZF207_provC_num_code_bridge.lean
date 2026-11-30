-- Prove2me | Theorems.hex_de.hex_5c.Thm_PalomarZF207_provC_num_code_bridge
-- name    : PalomarZF207.provC_num_code_bridge
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-29T22:45:36.391666+00:00
-- url     : https://prove2.me/theorems/de5c8348-f2d5-4d52-ae10-4f9681a30b45
-- title:
--   Universal vacuity, ZF absorption, and internal simultaneous numeral-code recursion for Calculus C
-- statement:
--   Establishes the syntactic and model-internal bridge connecting the $\chi$-translation, ZF absorption, and internal numeral-code recursion in every nonempty model $(V, E)$ of $\mathrm{ZF}$: (1) computes the exact $\chi_0(\kappa(\cdot))$ code of the $\Sigma_1$ provability box in terms of $N_{11}(n) = \chi_{[11,10]}(J_1(\mathrm{fNum}_n(0)))$; (2) proves renaming invariance of $\chi$ and commutation of variable renaming with the inner-ZF translation $J_e$; (3) proves universal vacuity $\vdash_{\mathcal{C}} \chi_{\mathrm{env}}(\theta) \to \forall v\,\chi_{\mathrm{env}}(\theta)$ for every label $v \ge 10$ outside $\mathrm{env}$; (4) lifts every ZF-valid open formula $\varphi(x_0, \dots, x_{m-1})$ to an internal Calculus $\mathcal{C}$ theorem in the context of the domain predicates $D_w$ and empty-marker hypothesis $C_{\emptyset}$; and (5) constructs via internal simultaneous recursion on $\omega^V$ definable numeral-code functions $n_{11}, n_{12} : \omega^V \to \omega^V$ agreeing with $N_{11}, N_{12}$ on standard numerals, obeying the mutual successor recurrence, and satisfying conditional vacuity in every variable label $v \ge 13$.
-- source:
--   J. Chang, Nonhalting and ZF-independence for a 207-state Turing machine (zf207.tex), Sections 5 & 8 (helper sub-theorem for PalomarZF207.provC_sigma1_complete)

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

namespace PalomarZF207

theorem provC_num_code_bridge :
    (∀ n : Nat,
      PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa (.ex (.and (PalomarZF207ChiGate.numForm n) PalomarZF207ChiGate.fArithProvC1Var))) =
      PalomarZF207Calc.Uc 10 (PalomarZF207Calc.Ic (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0))
        (PalomarZF207ChiGate.ExC 11 (PalomarZF207ChiGate.AndC (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0))
          (PalomarZF207ChiGate.AndC (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum n 0)))
            (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 PalomarZF207ChiGate.fArithProvC1Var))))))) ∧
    (∀ (f : Formula) (env1 env2 : List Nat) (r : Nat → Nat),
      Bound f env1.length →
      (∀ i, i < env1.length → env2.getD (r i) 0 = env1.getD i 0) →
      (∀ i, i < env1.length → r i < env2.length) →
      PalomarZF207ChiGate.chi env2 (rename r f) = PalomarZF207ChiGate.chi env1 f) ∧
    (∀ (φ : Formula) (r : Nat → Nat) (e : Nat),
      rename r (PalomarZF207ChiGate.J_trans e φ) = PalomarZF207ChiGate.J_trans (r e) (rename r φ)) ∧
    (∀ (φ : Formula) (e n : Nat), Bound φ n → e < n → Bound (PalomarZF207ChiGate.J_trans e φ) n) ∧
    Bound PalomarZF207ChiGate.fArithProvC1Var 1 ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ (env : List Nat), (∀ x, x ∈ env → 10 ≤ x) →
      ∀ (θ : Formula), Bound θ env.length →
      ∀ (v : Nat), 10 ≤ v → v ∉ env →
      ∀ r : V, PalomarZF207History.Numeral E
        (PalomarZF207Calc.Ic (PalomarZF207ChiGate.chi env θ) (PalomarZF207Calc.Uc v (PalomarZF207ChiGate.chi env θ))) r →
        PalomarZF207ChiGate.InternalProvC E r) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ (env : List Nat), (∀ x, x ∈ env → 11 ≤ x) →
      ∀ (φ : Formula), Bound φ env.length →
      (∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ s) →
      ∀ r : V, PalomarZF207History.Numeral E
        ((env.map (fun w => PalomarZF207ChiGate.chi [w, 10] (PalomarZF207ChiGate.fDomE 1 0)) ++
          [PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)]).foldr
          PalomarZF207Calc.Ic
          (PalomarZF207ChiGate.chi (env ++ [10]) (PalomarZF207ChiGate.J_trans env.length φ))) r →
        PalomarZF207ChiGate.InternalProvC E r) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∃ (n11 n12 : V → V) (fP : Formula) (ps : Nat → V),
        Bound fP 11 ∧
        (∀ k, PalomarZF207History.NatObject E k → PalomarZF207History.NatObject E (n11 k) ∧ PalomarZF207History.NatObject E (n12 k)) ∧
        (∀ k r11 r12, PalomarZF207History.NatObject E k →
          (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
            PalomarZF207History.NatObject E r11 ∧ PalomarZF207History.NatObject E r12 ∧ r11 = n11 k ∧ r12 = n12 k)) ∧
        (∀ m : Nat, ∀ km, PalomarZF207History.Numeral E m km →
          PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum m 0))) (n11 km) ∧
          PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [12, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum m 0))) (n12 km)) ∧
        (∀ k k', PalomarZF207History.NatObject E k → PalomarZF207History.Succ E k k' →
          (∃ v12 d12 s1211 a1 a2 n2 u2,
            PalomarZF207History.Numeral E 12 v12 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [12, 10] (PalomarZF207ChiGate.fDomE 1 0)) d12 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [12, 11, 10] (PalomarZF207ChiGate.J_trans 2 (PalomarZF207ChiGate.fSucc 0 1))) s1211 ∧
            (∃ ns i1, PalomarZF207Internal.CalcNc E s1211 ns ∧ PalomarZF207Internal.CalcIc E (n12 k) ns i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d12 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v12 n2 u2 ∧ PalomarZF207Internal.CalcNc E u2 (n11 k')) ∧
          (∃ v11 d11 s1112 a1 a2 n2 u2,
            PalomarZF207History.Numeral E 11 v11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0)) d11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 12, 10] (PalomarZF207ChiGate.J_trans 2 (PalomarZF207ChiGate.fSucc 0 1))) s1112 ∧
            (∃ ns i1, PalomarZF207Internal.CalcNc E s1112 ns ∧ PalomarZF207Internal.CalcIc E (n11 k) ns i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d11 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v11 n2 u2 ∧ PalomarZF207Internal.CalcNc E u2 (n12 k'))) ∧
        (∀ v : Nat, 13 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vc e0 u1 i1 r1 u2 i2 r2,
            PalomarZF207History.Numeral E v vc →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcUc E vc (n11 k) u1 → PalomarZF207Internal.CalcIc E (n11 k) u1 i1 → PalomarZF207Internal.CalcIc E e0 i1 r1 →
            PalomarZF207Internal.CalcUc E vc (n12 k) u2 → PalomarZF207Internal.CalcIc E (n12 k) u2 i2 → PalomarZF207Internal.CalcIc E e0 i2 r2 →
            PalomarZF207ChiGate.InternalProvC E r1 ∧ PalomarZF207ChiGate.InternalProvC E r2)) := by sorry

end PalomarZF207
