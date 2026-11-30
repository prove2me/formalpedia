-- Prove2me | Theorems.hex_f7.hex_f0.Thm_actuarial_c_root_lifetime_cashflow_conservation
-- name    : actuarial_c_root_lifetime_cashflow_conservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-13T06:23:48.465639+00:00
-- url     : https://prove2.me/theorems/f7f0b2c3-1131-4e99-9a02-826626be073d
-- title:
--   Life-assurance cashflows: mortality-law valuation, claims moments, premium balance and annuity identities
-- statement:
--   From one normalised finite mortality law and one discount basis, reconcile actual year-end death claims with death-mass sums, actual survivor payments with maturity probabilities, and the mutually exclusive endowment components. Independently establish finite insurance–annuity conservation and claim/endowment second moments. Extend the same valuation to a deferred period, delayed settlement and increasing death benefits. When the premium-annuity denominator is positive, establish zero expected loss at the net premium. Finally, reconcile the event-derived level assurance with the published commutation sum.
--
--   Mathematical relations:
--
--   $$
--   A_n^1+v^n S(n)+(1-v)\ddot a_n=1,
--   \qquad
--   \mathbb E[Z^2]=\sum_{j=0}^{h-1}v^{2(j+1)}b_j^2p_j.
--   $$
--
--   The zero-term and censoring boundaries remain explicit, and the net-premium identity is conditional on a strictly positive denominator. The declaration proves none of these claims yet; all are genuine open proof obligations.
-- source:
--   Original derived finite life-contingency specification; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, 3rd edition, Chapter 5, Section 5.7, endowment and annuity identity, printed p. 71. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml. The cited material establishes actuarial context and payment conventions. This particular finite Lean declaration is not a verbatim published theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cf.hex_73.Def_actuarial_c_alive
import Definitions.hex_01.hex_6d.Def_actuarial_c_death
import Definitions.hex_4b.hex_52.Def_actuarial_c_total
import Definitions.hex_ac.hex_c4.Def_actuarial_c_surv
import Definitions.hex_d4.hex_aa.Def_actuarial_c_path
import Definitions.hex_35.hex_94.Def_actuarial_c_epv
import Definitions.hex_df.hex_b9.Def_actuarial_c_massPV
import Definitions.hex_e3.hex_93.Def_actuarial_c_termPath
import Definitions.hex_5b.hex_88.Def_actuarial_c_term
import Definitions.hex_c5.hex_a5.Def_actuarial_c_purePath
import Definitions.hex_2f.hex_07.Def_actuarial_c_pure
import Definitions.hex_07.hex_30.Def_actuarial_c_pureMass
import Definitions.hex_86.hex_98.Def_actuarial_c_endowPath
import Definitions.hex_08.hex_ae.Def_actuarial_c_endow
import Definitions.hex_87.hex_22.Def_actuarial_c_due
import Definitions.hex_0c.hex_4a.Def_actuarial_c_second
import Definitions.hex_2f.hex_80.Def_actuarial_c_secondMass
import Definitions.hex_a5.hex_45.Def_actuarial_c_weightedDue
import Definitions.hex_af.hex_b9.Def_actuarial_c_differenceBenefit
import Definitions.hex_a1.hex_16.Def_actuarial_c_termSecond
import Definitions.hex_34.hex_6d.Def_actuarial_c_endowSecond
import Definitions.hex_73.hex_41.Def_actuarial_c_massCohort
import Definitions.hex_a7.hex_b0.Def_actuarial_faM

import Definitions.hex_2f.hex_7c.Def_actuarial_c_deferred
import Definitions.hex_79.hex_da.Def_actuarial_c_delayEPV
import Definitions.hex_47.hex_87.Def_actuarial_c_expectedLoss
import Definitions.hex_71.hex_06.Def_actuarial_c_inc
import Definitions.hex_fc.hex_4d.Def_actuarial_c_increasingDue
import Definitions.hex_04.hex_10.Def_actuarial_c_netPremium

open ActuarialAssurances

theorem actuarial_c_root_lifetime_cashflow_conservation (h n : ℕ) (v : ℝ) (b p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hm : total h p=1) (hn : n ≤ h) (hv : 0 < v) (hv1 : v ≤ 1) : (epv h v b p=massPV h v b p) ∧ (pure h n v p=pureMass h n v p) ∧ (endow h n v b p=term h n v b p+pure h n v p) ∧ (term h n v (fun _ => 1) p+pureMass h n v p+(1-v)*due h n v p=1) ∧ (second h v b p=secondMass h v b p) ∧ (endowSecond h n v b p=termSecond h n v b p+v^(2*n)*surv h p n) ∧ (epv h v b p+(1-v)*weightedDue h v b p+v^h*b (h-1)*surv h p h=differenceBenefit h v b p) ∧ (massPV h v (fun _ => 1) p=ActuarialFoundations.faM (massCohort h p) v h 0) ∧
(term h h v b p=term h n v b p+deferred h n (h-n) v b p) ∧
(delayEPV h 1 v b p=v*epv h v b p) ∧
(epv h v inc p+(1-v)*increasingDue h v p+(h : ℝ)*v^h*surv h p h=due h h v p) ∧
(0 < due h n v p → expectedLoss h n v (netPremium h n v b p) b p=0) := by sorry
