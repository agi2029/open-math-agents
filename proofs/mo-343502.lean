import OMAStatements.S_mo_343502
open OMA.S_mo_343502
private lemma schur_scalar_of_comm
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* V →ₗ[ℂ] V) (hirr : IsIrrep ρ)
    (T : V →ₗ[ℂ] V) (hcomm : ∀ g : G, T.comp (ρ g) = (ρ g).comp T) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have : Nontrivial V := hirr.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, ?_⟩
  let W : Submodule ℂ V := LinearMap.ker (T - c • LinearMap.id)
  have hW_inv : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W := by
    intro g v hv
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hv ⊢
    have h1 := LinearMap.congr_fun (hcomm g) v
    simp only [LinearMap.comp_apply] at h1
    rw [h1, hv, map_smul]
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hc
    exact hc hbot
  have hW_top : W = ⊤ := (hirr.2 W hW_inv).resolve_left hW_ne_bot
  ext v
  have hv : v ∈ W := hW_top ▸ Submodule.mem_top
  simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hv
  exact hv

private lemma part2_schur
    {Z D F V : Type*} [CommGroup Z] [Group D] [Group F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (iZ : F →* Z) (iD : F →* D)
    (ρ : Z × D →* V →ₗ[ℂ] V)
    (hirr : IsIrrep ρ)
    (hquot : ∀ f : F, ρ (iZ f, iD f) = LinearMap.id) :
    ∃! χ : Z →* ℂˣ,
      (∀ z : Z, ρ (z, 1) = (χ z : ℂ) • LinearMap.id) ∧
      IsIrrep (ρ.comp (MonoidHom.inr Z D)) ∧
      (∀ f : F, ρ (1, iD f) = ((χ (iZ f))⁻¹ : ℂ) • LinearMap.id) := by
  have : Nontrivial V := hirr.1
  have hscalar : ∀ z : Z, ∃ c : ℂ, ρ (z, 1) = c • LinearMap.id := by
    intro z
    apply schur_scalar_of_comm ρ hirr (ρ (z, 1))
    intro ⟨z', d'⟩
    ext v
    have hmul : (z, (1 : D)) * (z', d') = (z', d') * (z, (1 : D)) := by
      ext <;> simp [mul_comm]
    have h1 := congrArg (fun f : V →ₗ[ℂ] V => f v) (by
      calc (ρ (z, 1)).comp (ρ (z', d')) = ρ ((z, 1) * (z', d')) := by rw [map_mul]; rfl
        _ = ρ ((z', d') * (z, 1)) := by rw [hmul]
        _ = (ρ (z', d')).comp (ρ (z, 1)) := by rw [map_mul]; rfl)
    exact h1
  choose c hc using hscalar
  have hne : ∀ c1 c2 : ℂ, c1 • (LinearMap.id : V →ₗ[ℂ] V) = c2 • LinearMap.id → c1 = c2 := by
    intro c1 c2 h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := LinearMap.congr_fun h v
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
    exact smul_left_injective ℂ hv h1
  have hc_one : c 1 = 1 := by
    apply hne
    rw [← hc 1, show ((1 : Z), (1 : D)) = 1 from rfl, map_one, one_smul]
    rfl
  have hc_mul : ∀ z1 z2 : Z, c (z1 * z2) = c z1 * c z2 := by
    intro z1 z2
    apply hne
    rw [← hc (z1 * z2), show (z1 * z2, (1 : D)) = (z1, 1) * (z2, 1) by ext <;> simp]
    rw [map_mul]
    ext v
    have h1 := hc z1
    have h2 := hc z2
    change (ρ (z1, 1)) ((ρ (z2, 1)) v) = (c z1 * c z2) • v
    rw [h1, h2]
    simp [mul_smul]
    exact smul_comm _ _ _
  have hc_ne_zero : ∀ z : Z, c z ≠ 0 := by
    intro z hz
    have h := hc_mul z z⁻¹
    rw [mul_inv_cancel, hc_one, hz, zero_mul] at h
    exact one_ne_zero h
  let χ : Z →* ℂˣ := {
    toFun := fun z => Units.mk0 (c z) (hc_ne_zero z)
    map_one' := Units.ext hc_one
    map_mul' := fun z1 z2 => Units.ext (hc_mul z1 z2)
  }
  refine ⟨χ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z
    exact hc z
  · refine ⟨hirr.1, fun W hW => hirr.2 W ?_⟩
    intro ⟨z, d⟩ v hv
    have hsplit : (z, d) = (z, 1) * (1, d) := by ext <;> simp
    rw [hsplit, map_mul]
    change (ρ (z, 1)) ((ρ (1, d)) v) ∈ W
    rw [hc z]
    exact W.smul_mem (c z) (hW d v hv)
  · intro f
    have hsplit : (iZ f, iD f) = (iZ f, 1) * (1, iD f) := by ext <;> simp
    have h1 : (ρ (iZ f, 1)).comp (ρ (1, iD f)) = LinearMap.id := by
      have hm := map_mul ρ (iZ f, 1) (1, iD f)
      rw [← hsplit, hquot f] at hm
      exact hm.symm
    ext v
    have hv := LinearMap.congr_fun h1 v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hc (iZ f), LinearMap.smul_apply] at hv ⊢
    have hinv : (χ (iZ f) : ℂ)⁻¹ * (χ (iZ f) : ℂ) = 1 := inv_mul_cancel₀ (hc_ne_zero (iZ f))
    calc (ρ (1, iD f)) v = (1 : ℂ) • (ρ (1, iD f)) v := (one_smul ℂ _).symm
      _ = ((χ (iZ f) : ℂ)⁻¹ * (χ (iZ f) : ℂ)) • (ρ (1, iD f)) v := by rw [hinv]
      _ = (χ (iZ f) : ℂ)⁻¹ • ((χ (iZ f) : ℂ) • (ρ (1, iD f)) v) := by rw [mul_smul]
      _ = ((χ (iZ f))⁻¹ : ℂ) • v := by rw [show (χ (iZ f) : ℂ) = c (iZ f) from rfl, hv]
  · intro χ' ⟨hχ', _, _⟩
    ext z
    apply hne
    rw [← hχ' z, hc z]
    rfl

private lemma descendAction {A B : Type*} [Group A] [Group B]
    {M : Type*} [Monoid M] (p : A →* B) (hp : Function.Surjective p)
    (f : A →* M) (h : ∀ a, p a = 1 → f a = 1) :
    ∃ r : B →* M, ∀ a, r (p a) = f a := by
  choose s hs using hp
  have eq : ∀ a b, p a = p b → f a = f b := by
    intro a b hab
    have hh := h (b⁻¹ * a) (by rw [map_mul, map_inv, hab, inv_mul_cancel])
    calc f a = f (b * (b⁻¹ * a)) := by rw [mul_inv_cancel_left]
      _ = f b := by rw [map_mul, hh, mul_one]
  exact ⟨{ toFun := fun b => f (s b)
           map_one' := h _ (hs 1)
           map_mul' := fun a b => by rw [← map_mul]; exact eq _ _ (by rw [hs, map_mul, hs, hs]) },
    fun a => eq _ _ (hs _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_343502.main := by
  intro Z D G _ _ _ V _ _ P _
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hr hi
    let r := ρ.comp P.π
    have hir : IsIrrep r := by
      refine ⟨hi.1, fun L h => hi.2 L ?_⟩
      intro g
      obtain ⟨x, rfl⟩ := P.onto g
      exact h x
    obtain ⟨χ, ⟨hz, hd, _⟩, _⟩ := part2_schur (1 : Unit →* Z) (1 : Unit →* D) r hir
      (fun _ => by change r 1 = 1; exact map_one r)
    let σ := r.comp (MonoidHom.inr Z D)
    have act : Realizes P ρ χ σ := by
      intro z d v
      change r (z, d) v = (χ z : ℂ) • r (1, d) v
      rw [show (z,d) = (z, (1 : D)) * (1,d) by simp, map_mul, hz]
      rfl
    refine ⟨χ, σ, ⟨?_, ?_, hd, ?_⟩, act⟩
    · have : Nontrivial V := hi.1
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
      obtain ⟨n,a,b,hab⟩ := hr v l
      have hh : (fun z => l (ρ (P.π (z,1)) v)) ∈ P.rz := by
        have eq : (fun z => l (ρ (P.π (z,1)) v)) =
            ∑ i, (a i).val * algebraMap ℂ (Z → ℂ) ((b i).val 1) := by
          funext z
          rw [Finset.sum_apply]
          exact hab z 1
        rw [eq]
        exact P.rz.sum_mem fun i _ => P.rz.mul_mem (a i).property (P.rz.algebraMap_mem _)
      change (fun z => l (r (z,1) v)) ∈ P.rz at hh
      simpa only [hz, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hl,
        smul_eq_mul, mul_one] using hh
    · intro v l
      obtain ⟨n,a,b,hab⟩ := hr v l
      have eq : (fun d => l (σ d v)) =
          ∑ i, algebraMap ℂ (D → ℂ) ((a i).val 1) * (b i).val := by
        funext d
        rw [Finset.sum_apply]
        exact hab 1 d
      rw [eq]
      exact P.rd.sum_mem fun i _ => P.rd.mul_mem (P.rd.algebraMap_mem _) (b i).property
    · intro z d h v
      rw [← act, h, map_one]; rfl
  · intro χ σ h
    let f : Z × D →* Module.End ℂ V :=
      { toFun := fun x => (χ x.1 : ℂ) • σ x.2
        map_one' := by simp
        map_mul' := by
          intro a b
          ext v
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, LinearMap.smul_apply, Module.End.mul_apply, map_smul, mul_smul]
          exact smul_comm _ _ _ }
    obtain ⟨ρ, hρ⟩ := descendAction P.π P.onto f (by
      rintro ⟨z,d⟩ he
      ext v
      exact h.2.2.2 z d he v)
    have act : Realizes P ρ χ σ := fun z d v => LinearMap.congr_fun (hρ (z,d)) v
    refine ⟨ρ, ⟨?_, ?_, act⟩, ?_⟩
    · intro v l
      refine ⟨1, fun _ => ⟨_, h.1⟩, fun _ => ⟨_, h.2.1 v l⟩, ?_⟩
      intro z d
      rw [act, map_smul, smul_eq_mul, Fin.sum_univ_one]
    · refine ⟨h.2.2.1.1, fun L hL => h.2.2.1.2 L ?_⟩
      intro d v hv
      simpa [act 1 d v] using hL (P.π (1,d)) v hv
    · intro τ ht
      ext g v
      obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
      rw [ht.2.2, act]
  · intro U _ _ _ ρ τ χ ψ σ δ hi hρ hτ e
    constructor
    · intro he
      constructor
      · have : Nontrivial V := hi.1
        obtain ⟨v,hv⟩ := exists_ne (0 : V)
        ext z
        apply smul_left_injective ℂ (show e v ≠ 0 from fun h => hv (e.injective (h.trans (map_zero e).symm)))
        simpa [hρ z 1 v, hτ z 1 (e v)] using he (P.π (z,1)) v
      · intro d v
        simpa [hρ 1 d v, hτ 1 d (e v)] using he (P.π (1,d)) v
    · rintro ⟨rfl, hd⟩ g v
      obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
      rw [hρ, hτ, map_smul, hd d v]
