require import AllCore Int List.
require import F4_External_FreshQ_Criterion.
require import F4_Groupwide_Taint_Recovery_Criterion.

(* Successor admission rule for the selected two-member C1 -> E2 -> E3 -> Q3
   trace. The older candidate accepts a later clean committer but can miss
   the still-compromised recipient's decryption route. The groupwide rule
   requires that the exposed member first updates its own path. Both must
   hold. This file proves only event-level eligibility. Native derivation of
   fresh entropy and recipient status, complete retained-copy coverage, and
   the QPT real-or-random bound remain separate obligations. *)

op f4_successor_freshq
    (trace : f4_fresh_event list) (ch : f4_fresh_event) : bool =
  f4_freshq_candidate trace ch /\
  f4_strict_freshq_candidate trace ch.

lemma f4_c1_e2_e3_admits_successor_challenge
    (exposure recovery honest ch : f4_fresh_event) :
  exposure.`ff_kind = f4_kind_corrupt =>
  exposure.`ff_member_active =>
  exposure.`ff_group = ch.`ff_group =>
  exposure.`ff_secret_kind = ch.`ff_secret_kind =>
  exposure.`ff_index < recovery.`ff_index =>
  recovery.`ff_index < honest.`ff_index =>
  honest.`ff_index < ch.`ff_index =>
  recovery.`ff_epoch_before = exposure.`ff_epoch_after =>
  recovery.`ff_epoch_after = recovery.`ff_epoch_before + 1 =>
  honest.`ff_epoch_before = recovery.`ff_epoch_after =>
  honest.`ff_epoch_after = honest.`ff_epoch_before + 1 =>
  ch.`ff_epoch_after = honest.`ff_epoch_after =>
  recovery.`ff_kind = f4_kind_internal_commit =>
  recovery.`ff_group = ch.`ff_group =>
  recovery.`ff_committer = exposure.`ff_member =>
  recovery.`ff_accepted => recovery.`ff_authenticated =>
  recovery.`ff_full_update_path => recovery.`ff_fresh_update_path =>
  recovery.`ff_target_is_recipient =>
  honest.`ff_kind = f4_kind_internal_commit =>
  honest.`ff_group = ch.`ff_group =>
  honest.`ff_committer <> exposure.`ff_member =>
  honest.`ff_accepted => honest.`ff_authenticated =>
  honest.`ff_epoch_before < honest.`ff_epoch_after =>
  honest.`ff_full_update_path => honest.`ff_fresh_update_path =>
  honest.`ff_target_is_recipient =>
  ch.`ff_kind = f4_kind_challenge =>
  f4_successor_freshq [exposure; recovery; honest] ch.
proof.
  move=> hkind hactive hgroup hsecret h01 h12 h23
    hepoch01 hepoch2 hepoch23 hepoch_inc hepochq
    hrkind hrgroup hrmember hracc hrauth hrpath hrfresh hrrecipient
    hkind3 hgroup3 hother hacc3 hauth3 hepoch3 hpath3 hfresh3
    hrecipient3 hchallenge.
  rewrite /f4_successor_freshq /f4_freshq_candidate
    /f4_healed_since_last_exposure /f4_internal_heal_witness
    /f4_committer_unexposed_before
    /f4_exposure_after_commit_before_challenge
    /f4_strict_freshq_candidate /f4_unhealed_native_exposure
    /f4_exposure_has_native_recovery /f4_native_recovery_candidate
    /f4_relevant_exposure /f4_is_exposure_event /=.
  by smt().
qed.

(* The same event list does not become eligible merely because E3 was
   accepted: a successful target-class disclosure after E3 needs another
   qualifying recovery. This is a structural veto, not a secrecy theorem. *)
lemma f4_later_target_reveal_resets_successor_admission
    (exposure recovery honest later ch : f4_fresh_event) :
  exposure.`ff_kind = f4_kind_corrupt =>
  later.`ff_kind = f4_kind_reveal =>
  later.`ff_member_active =>
  later.`ff_group = ch.`ff_group =>
  later.`ff_secret_kind = ch.`ff_secret_kind =>
  recovery.`ff_index < later.`ff_index =>
  honest.`ff_index < later.`ff_index =>
  later.`ff_index < ch.`ff_index =>
  !f4_successor_freshq [exposure; recovery; honest; later] ch.
proof.
  move=> hexkind hkind hactive hgroup hsecret hrecovery hbefore hafter.
  rewrite /f4_successor_freshq /f4_strict_freshq_candidate
    /f4_unhealed_native_exposure /f4_exposure_has_native_recovery
    /f4_native_recovery_candidate /f4_relevant_exposure
    /f4_is_exposure_event /=.
  by smt().
qed.
