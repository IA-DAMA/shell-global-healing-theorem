require import AllCore Int List.
require import F4_External_FreshQ_Criterion.
require import F4_Groupwide_Taint_Recovery_Criterion.

(* Successor admission rule for the selected two-member C1 -> E2 -> E3 -> Q3
   trace. The older candidate accepts a later clean committer but can miss
   the still-compromised recipient's decryption route. The groupwide rule
   requires that the exposed member first updates its own path, certified
   by the committer's retained pending-path state. The later honest update
   requires the exposed member's recipient-path decryption. Both must hold.
   This file proves only event-level eligibility. Native derivation of
   fresh entropy and recipient status, complete retained-copy coverage, and
   the QPT real-or-random bound remain separate obligations. *)

op f4_successor_freshq
    (trace : f4_fresh_event list) (ch : f4_fresh_event) : bool =
  f4_freshq_candidate trace ch /\
  f4_strict_freshq_candidate trace ch.

(* The source-to-model meaning of each field is a separate refinement
   obligation. A retained recovery root alone is insufficient: the
   adversary must also obtain the target archive and an exact exporter
   route from it. The selected native tests exercise the latter route in
   isolation, not an actual adversary's possession of the former two. *)
type f4_recovery_archive_view = {
  ra_root_retained : bool;
  ra_capsule_and_blocks_available : bool;
  ra_capsule_opens_to_custody : bool;
  ra_snapshot_opens_selected_exporter : bool;
  ra_group : int;
  ra_epoch : int;
}.

op f4_recovery_archive_reaches_selected
    (v : f4_recovery_archive_view) (ch : f4_fresh_event) : bool =
  v.`ra_root_retained /\
  v.`ra_capsule_and_blocks_available /\
  v.`ra_capsule_opens_to_custody /\
  v.`ra_snapshot_opens_selected_exporter /\
  v.`ra_group = ch.`ff_group /\
  v.`ra_epoch = ch.`ff_epoch_after.

op f4_successor_freshq_with_recovery
    (trace : f4_fresh_event list) (ch : f4_fresh_event)
    (v : f4_recovery_archive_view) : bool =
  f4_successor_freshq trace ch /\
  !f4_recovery_archive_reaches_selected v ch.

lemma f4_recovery_archive_route_vetoes_successor
    (trace : f4_fresh_event list) (ch : f4_fresh_event)
    (v : f4_recovery_archive_view) :
  f4_recovery_archive_reaches_selected v ch =>
  !f4_successor_freshq_with_recovery trace ch v.
proof. move=> hroute; by rewrite /f4_successor_freshq_with_recovery hroute. qed.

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
  recovery.`ff_committer_own_path_verified =>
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

(* The selected native witness records BOTH a successful E1 exporter Reveal
   and an E1 full-state Corrupt before the exposed member's E2 own update.
   Each disclosure must be recovered; projecting only Corrupt would erase an
   actual adversarial capability from the challenge chronology. *)
lemma f4_c1_reveal_corrupt_e2_e3_admits_successor_challenge
    (reveal exposure recovery honest ch : f4_fresh_event) :
  reveal.`ff_kind = f4_kind_reveal =>
  exposure.`ff_kind = f4_kind_corrupt =>
  reveal.`ff_member_active => exposure.`ff_member_active =>
  reveal.`ff_member = exposure.`ff_member =>
  reveal.`ff_group = exposure.`ff_group =>
  reveal.`ff_secret_kind = exposure.`ff_secret_kind =>
  exposure.`ff_group = ch.`ff_group =>
  exposure.`ff_secret_kind = ch.`ff_secret_kind =>
  reveal.`ff_index < exposure.`ff_index =>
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
  recovery.`ff_committer_own_path_verified =>
  honest.`ff_kind = f4_kind_internal_commit =>
  honest.`ff_group = ch.`ff_group =>
  honest.`ff_committer <> exposure.`ff_member =>
  honest.`ff_accepted => honest.`ff_authenticated =>
  honest.`ff_epoch_before < honest.`ff_epoch_after =>
  honest.`ff_full_update_path => honest.`ff_fresh_update_path =>
  honest.`ff_target_is_recipient =>
  ch.`ff_kind = f4_kind_challenge =>
  f4_successor_freshq [reveal; exposure; recovery; honest] ch.
proof.
  move=> hrev hcor hrevactive hcoractive hmember hgroup hclass
    hchgroup hchclass hrevcor hcorrec hrec_hon hhonch
    hepoch01 hepoch2 hepoch23 hepoch_inc hepochq
    hrkind hrgroup hrmember hracc hrauth hrpath hrfresh hrown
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
