# Guia completo do arquivo `merge_sort.v`

Este documento explica o arquivo de provas `src/merge_sort.v`, cobrindo a sintaxe do Rocq, a utilidade de cada definição, o funcionamento dos lemas e como as peças se encaixam para provar a correção do Mergesort.

---

## Sumário

1. [Imports e configuração](#1-imports-e-configuração)
2. [Definição de `len`](#2-definição-de-len)
3. [Função `merge`](#3-função-merge)
4. [Definição de `le_all`](#4-definição-de-le_all)
5. [Lema `le_all_sorted`](#5-lema-le_all_sorted)
6. [Lema `sorted_le_all`](#6-lema-sorted_le_all)
7. [Lema `merge_permuta`](#7-lema-merge_permuta)
8. [Lema `merge_correto`](#8-lema-merge_correto)
9. [Função `mergesort`](#9-função-mergesort)
10. [Teorema `mergesort_correto`](#10-teorema-mergesort_correto)
11. [Mapa de dependências](#11-mapa-de-dependências)
12. [Referência rápida de sintaxe e táticas](#12-referência-rápida-de-sintaxe-e-táticas)

---

## 1. Imports e configuração

```coq
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import Recdef.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Sorted.
From Stdlib Require Import Permutation.

Set Warnings "-unused-pattern-matching-variable".
```

### O que cada import traz

| Import | O que oferece |
|--------|--------------|
| `List` | Tipo `list`, funções `length`, `firstn`, `skipn`, `app` (`++`), `In`, `app_nil_r`, `firstn_skipn`, `in_app_or` |
| `ListNotations` | Notações `[]`, `[a; b]`, `h :: t` |
| `Recdef` | Comando `Function` com `{measure ...}` para recursão não estrutural |
| `Arith` | Lemas sobre `nat`: `Nat.div2`, `Nat.le_div2_diag_l`, `Nat.lt_div2`, etc. |
| `Lia` | Tática `lia`: resolve objetivos aritméticos lineares automaticamente |
| `Sorted` | Predicado indutivo `Sorted` e `HdRel` |
| `Permutation` | Predicado `Permutation` e lemas como `perm_skip`, `Permutation_middle`, `Permutation_trans`, `Permutation_sym`, `Permutation_in`, `Permutation_app` |

### `Set Warnings "-unused-pattern-matching-variable"`

Silencia o aviso do Rocq quando um padrão de casamento tem variáveis não usadas (ex: `l0`, `l1`). Isso ocorre porque `functional induction` gera casos com nomes automáticos que nem sempre aparecem na prova.

---

## 2. Definição de `len`

```coq
Definition len (p : list nat * list nat) := length (fst p) + length (snd p).
```

### O que é

`len` é uma **medida de terminação** para a função `merge`. Ela recebe um **par de listas** `(l1, l2)` e retorna a **soma dos comprimentos**.

### Por que é necessária

O Rocq exige que toda função recursiva termine. A recursão de `merge` não é **estrutural** — em cada chamada, apenas *uma* das listas do par diminui:

```
merge (h1::l1, h2::l2)
  → se h1 ≤ h2: merge (l1, h2::l2)   -- l1 diminuiu, l2 ficou igual
  → senão:       merge (h1::l1, l2)   -- l2 diminuiu, l1 ficou igual
```

A soma `length l1 + length l2` **sempre diminui em 1** a cada chamada. O Rocq aceita isso como prova de terminação.

### Sintaxe

- `Definition nome (param : tipo) := expr.` — define uma função ou constante.
- `fst p` e `snd p` — primeiro e segundo componentes de um par `p : A * B`.
- `length l` — comprimento de uma lista `l`.

---

## 3. Função `merge`

```coq
Function merge (p : list nat * list nat) {measure len p} :=
  match p with
  | ([], l2)         => l2
  | (l1, [])         => l1
  | (h1::l1, h2::l2) =>
      if h1 <=? h2
      then h1 :: (merge (l1, h2::l2))
      else h2 :: (merge (h1::l1, l2))
  end.
Proof.
  - auto.
  - intros.
  unfold len.
  simpl.
  lia.
Qed.
```

### O que faz

`merge` intercala **duas listas já ordenadas** em uma única lista ordenada.

| Caso | Condição | Resultado |
|------|----------|-----------|
| `([], l2)` | primeira vazia | retorna `l2` |
| `(l1, [])` | segunda vazia | retorna `l1` |
| `(h1::l1, h2::l2)` com `h1 ≤ h2` | primeira cabeça é menor | `h1 :: merge(l1, h2::l2)` |
| `(h1::l1, h2::l2)` com `h1 > h2` | segunda cabeça é menor | `h2 :: merge(h1::l1, l2)` |

### Sintaxe relevante

- `Function nome (param) {measure f} := ...` — define função recursiva com medida de terminação `f`. O Rocq gera obrigações de prova de que `f` decresce.
- `match expr with | padrão => resultado | ... end` — casamento de padrões.
- `h1 <=? h2` — comparação booleana de naturais. Retorna `true` ou `false`. Diferente de `h1 <= h2`, que é uma **proposição**.
- `h :: t` — constrói uma lista com cabeça `h` e cauda `t`.

### O bloco `Proof. ... Qed.`

Após `Function ... {measure}`, o Rocq gera **obrigações de terminação** — uma para cada chamada recursiva. Cada obrigação pede a prova de que `len` decresce.

- **Caso 1** (`auto`): `len (l1, h2::l2) < len (h1::l1, h2::l2)`. `auto` resolve porque é aritmeticamente óbvio (remove `h1`).
- **Caso 2** (`unfold len. simpl. lia`): `len (h1::l1, l2) < len (h1::l1, h2::l2)`. `unfold len` expande a definição, `simpl` calcula `length`, `lia` fecha a aritmética (`h2` foi removido, o total diminuiu 1).

---

## 4. Definição de `le_all`

```coq
Definition le_all x l := forall y, In y l -> x <= y.
```

### O que é

`le_all x l` afirma que o número `x` é **menor ou igual a todos os elementos** da lista `l`. É uma propriedade auxiliar usada para simplificar as provas de ordenação.

### Por que é útil

O predicado `Sorted` exige que cada elemento seja ≤ ao próximo imediato. Para inserir um elemento `x` na cabeça de uma lista, precisamos de algo mais forte: que `x ≤ y` para **todo** `y` na lista — não apenas o primeiro. `le_all` captura exatamente isso.

### Sintaxe

- `forall y, P y` — "para todo `y`, vale `P y`".
- `In y l` — `y` pertence à lista `l` (definido indutivamente na biblioteca).
- `x <= y` — relação de ordem sobre `nat`.

---

## 5. Lema `le_all_sorted`

```coq
Lemma le_all_sorted : forall l x, Sorted le l -> le_all x l -> Sorted le (x::l).
```

### O que diz

Se a lista `l` está ordenada **e** `x` é menor ou igual a todos os elementos de `l`, então `x::l` também está ordenada.

### Por que é necessário

Nos casos recursivos de `merge_correto`, após escolher o menor elemento da cabeça, precisamos provar que a lista resultante está ordenada. Isso significa:
1. A cauda (resultado recursivo) está ordenada — vem da hipótese de indução.
2. O elemento inserido na cabeça é ≤ a **todos** os elementos da cauda — provado usando `le_all_sorted`.

### Como funciona a prova

```coq
Proof.
  intros l x Hl Hx. destruct l as [| h t].
  - constructor; [auto | constructor].       (* caso l = [] *)
  - constructor; auto. constructor. apply Hx. left. reflexivity.
Qed.
```

**Caso `l = []`**: `x::[]` é ordenada trivialmente. `constructor` aplica `Sorted_cons`, pedindo `Sorted le []` (resolvido por `auto`) e `HdRel le x []` (resolvido por `constructor`).

**Caso `l = h::t`**: precisamos mostrar `x <= h`. Isso vem de `Hx h (left ... refl)` — `h` é o primeiro elemento de `l`, então `In h l` é trivialmente `left reflexivity`.

### Sintaxe de táticas

- `intros` — introduz variáveis e hipóteses no contexto.
- `destruct l as [| h t]` — divide em `l = []` e `l = h::t`.
- `constructor` — aplica o construtor adequado do tipo indutivo do objetivo.
- `left. reflexivity` — prova `In h (h::t)` escolhendo o caso "está na cabeça".

---

## 6. Lema `sorted_le_all`

```coq
Lemma sorted_le_all : forall l x, Sorted le (x::l) -> le_all x l.
```

### O que diz

Se `x::l` está ordenada, então `x <= y` para **todo** `y` em `l`.

É a direção inversa de `le_all_sorted`. Juntos, eles conectam `Sorted` e `le_all`.

### Por que é necessário

Em `merge_correto`, precisamos provar que o elemento escolhido para a cabeça é ≤ a **todos** os elementos do resultado. Quando `y` vem da segunda lista `h2::l2` (ordenada), `sorted_le_all l2 h2 H2` nos dá `h2 <= y`. Combinando com `h1 <= h2` (a condição do `if`), obtemos `h1 <= y` por transitividade.

### Como funciona a prova

```coq
Proof.
  induction l as [| h t IH]; intros x H.
  - unfold le_all. intros y Hy. inversion Hy.     (* l = [] *)
  - unfold le_all. intros y Hy.
    inversion H as [| ? ? H_sorted H_hd]. subst.
    inversion H_hd as [| ? ? H_le]. subst.
    destruct Hy as [Eq | In_t].
    + subst. exact H_le.                           (* y = h *)
    + assert (le_all h t). { apply IH. exact H_sorted. }
      unfold le_all in H0.
      assert (h <= y) by (apply H0; auto).
      lia.                                         (* x <= h <= y *)
Qed.
```

**Caso `l = []`**: `le_all x []` é vazio. `inversion Hy` fecha o objetivo pois `In y []` é impossível.

**Caso `l = h::t`**:
- `inversion H` extrai `H_sorted : Sorted le (h::t)` e `H_hd : HdRel le x (h::t)`.
- `inversion H_hd` extrai `H_le : x <= h`.
- Se `y = h`: `x <= h` é exatamente `H_le`.
- Se `y ∈ t`: pela HI, `h <= y`. Por `x <= h` e `h <= y`, `lia` conclui `x <= y`.

---

## 7. Lema `merge_permuta`

```coq
Lemma merge_permuta : forall (l1 l2 : list nat), Permutation (l1 ++ l2) (merge(l1,l2)).
```

### O que diz

O resultado de `merge(l1, l2)` é uma **permutação** de `l1 ++ l2`. Em outras palavras: `merge` não cria nem remove elementos — apenas os reorganiza.

### Por que é necessário

- Em `merge_correto`: usamos `merge_permuta` para converter "pertencer ao resultado" em "pertencer a `l1 ++ l2`", onde podemos usar as hipóteses de ordenação.
- Em `mergesort_correto`: para provar que `mergesort l` é permutação de `l`.

### Como funciona a prova

```coq
Proof.
  enough (forall p : list nat * list nat,
    Permutation (fst p ++ snd p) (merge p)) as H
    by (intros l1 l2; exact (H (l1, l2))).
  intro p.
  functional induction (merge p).
  - simpl. apply Permutation_refl.
  - simpl. rewrite app_nil_r. apply Permutation_refl.
  - simpl in *. apply perm_skip. exact IHl.
  - simpl in *.
    eapply Permutation_trans.
    + exact (Permutation_sym (Permutation_middle (h1::l1) l2 h2)).
    + apply perm_skip. exact IHl.
Qed.
```

#### O padrão `enough`

```coq
enough (forall p : list nat * list nat, P p) as H
  by (intros l1 l2; exact (H (l1, l2))).
```

Essa construção reduz o objetivo original (`forall l1 l2, P (l1, l2)`) a uma versão com um **par explícito** `p`. Isso é necessário porque `functional induction` só funciona bem quando o argumento é uma única variável — não dois.

#### `functional induction (merge p)`

Aplica o princípio de indução gerado pelo `Function merge`. Produz um caso para cada ramo da definição:

| Caso | Hipótese de indução (`IHl`) |
|------|------------------------------|
| `p = ([], l2)` | nenhuma |
| `p = (l1, [])` | nenhuma |
| `p = (h1::l1, h2::l2)`, `h1 <= h2` | `Permutation (l1 ++ h2::l2) (merge(l1, h2::l2))` |
| `p = (h1::l1, h2::l2)`, `h1 > h2`  | `Permutation ((h1::l1) ++ l2) (merge(h1::l1, l2))` |

#### Caso 3 — `h1 <= h2`: resultado `h1 :: merge(l1, h2::l2)`

`perm_skip` diz: se `Permutation A B`, então `Permutation (h::A) (h::B)`. Aplicando com `h = h1`, reduzimos a `IHl`.

#### Caso 4 — `h1 > h2`: resultado `h2 :: merge(h1::l1, l2)`

`h2` **não** é a cabeça de `h1::l1 ++ h2::l2` — ele está no meio. Precisamos "movê-lo" para a frente.

`Permutation_middle l l' a : Permutation (a :: l ++ l') (l ++ a :: l')`

Então `Permutation_middle (h1::l1) l2 h2 : Permutation (h2 :: (h1::l1) ++ l2) ((h1::l1) ++ h2::l2)`.

Usamos `Permutation_sym` para inverter:
`Permutation_sym ... : Permutation ((h1::l1) ++ h2::l2) (h2 :: (h1::l1) ++ l2)`.

Depois `perm_skip h2` + `IHl` fecha o objetivo.

---

## 8. Lema `merge_correto`

```coq
Lemma merge_correto : forall l1 l2, Sorted le l1 -> Sorted le l2 -> Sorted le (merge (l1,l2)).
```

### O que diz

Se `l1` e `l2` estão ordenadas, então `merge(l1, l2)` também está ordenada.

### Por que é necessário

É usado diretamente em `mergesort_correto`: no caso recursivo, após ordenar as duas metades, aplicamos `merge_correto` para garantir que a intercalação final também está ordenada.

### Argumento central: como provar que a cabeça é ≤ todos os demais

Para o caso `h1 <= h2`, o resultado é `h1 :: merge(l1, h2::l2)`. Precisamos provar `le_all h1 (merge(l1, h2::l2))`:

**Passo 1:** `merge_permuta` + `Permutation_in` converte `y ∈ merge(l1, h2::l2)` em `y ∈ l1 ++ h2::l2`.

**Passo 2:** Se `y ∈ l1`: `sorted_le_all l1 h1 H1` dá `h1 <= y`.

**Passo 3:** Se `y = h2`: `h1 <= h2` é exatamente `e0` (a condição do `if`).

**Passo 4:** Se `y ∈ l2`: `sorted_le_all l2 h2 H2` dá `h2 <= y`. Por `e0` e transitividade, `h1 <= y`.

### Sobre `e0`

Após `functional induction (merge p)` com par abstrato, a condição booleana do `if` é nomeada `e0`. Conversões:
- `Nat.leb_le : h1 <=? h2 = true <-> h1 <= h2`
- `Nat.leb_nle : h1 <=? h2 = false <-> ¬(h1 <= h2)`

### Sobre `inversion H1; auto`

`H1 : Sorted le (h1::l1)`. `inversion H1` extrai `Sorted le l1` (que a hipótese de indução `IHl` precisa). `auto` fecha o subobjetivo gerado.

---

## 9. Função `mergesort`

```coq
Function mergesort (l : list nat) {measure length l} :=
  match l with
  | []          => []
  | [h]         => [h]
  | h1::h2::l'  =>
      let l1_half := Nat.div2 (length l) in
      let l1      := firstn l1_half l in
      let l2      := skipn  l1_half l in
      merge (mergesort l1, mergesort l2)
  end.
Proof.
  - intros. rewrite length_skipn.
    apply Nat.sub_lt. apply Nat.le_div2_diag_l. simpl. apply Nat.lt_0_succ.
  - intros. rewrite length_firstn.
    apply Nat.le_lt_trans with (Nat.div2 (length (h1 :: h2 :: l'))).
    + lia.
    + apply Nat.lt_div2. simpl. lia.
Qed.
```

### O que faz

| Caso | Entrada | Saída |
|------|---------|-------|
| `[]` | lista vazia | `[]` |
| `[h]` | lista com 1 elemento | `[h]` |
| `h1::h2::l'` | lista com ≥ 2 elementos | divide ao meio, ordena recursivamente, intercala |

A divisão é feita por:
- `l1_half = length(l) / 2` (divisão inteira)
- `l1 = firstn l1_half l` — primeiros `l1_half` elementos
- `l2 = skipn  l1_half l` — elementos restantes

### Terminação

A medida é `length l`.

**Para `mergesort (skipn l1_half l)`:**
`length_skipn` + `Nat.sub_lt` + `Nat.le_div2_diag_l` provam `length(skipn ...) < length l`.

**Para `mergesort (firstn l1_half l)`:**
`length_firstn` (diz `length(firstn n l) = min n (length l)`) + `Nat.lt_div2` (diz `div2 n < n` para `n > 0`) provam `length(firstn ...) < length l`.

### Atenção: variáveis `let` após `functional induction`

Usar `let l1 := firstn l1_half l` é apenas para legibilidade. **Após `functional induction`, essas variáveis não ficam disponíveis** como hipóteses — é necessário usar as expressões completas `firstn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l')` nas provas.

---

## 10. Teorema `mergesort_correto`

```coq
Theorem mergesort_correto : forall l,
  Sorted le (mergesort l) /\ Permutation l (mergesort l).
```

### O que diz

Para **qualquer** lista `l` de números naturais:
1. `mergesort l` está ordenada de forma crescente.
2. `mergesort l` é uma permutação de `l` (mesmos elementos, mesmas quantidades).

Este é o **resultado principal** do projeto — zero `Admitted`.

### Casos base

**`l = []`:** `split; constructor` resolve ambas as propriedades com `Sorted_nil` e `perm_nil`.

**`l = [h]`:** `repeat constructor` prova `Sorted le [h]`; `Permutation_refl` prova `Permutation [h] [h]`.

### Caso recursivo `l = h1::h2::l'`

As hipóteses de indução (nomeadas `IHl0` e `IHl1`) contêm as duas propriedades para cada metade:

```
IHl0 : Sorted le (mergesort l1) /\ Permutation l1 (mergesort l1)
IHl1 : Sorted le (mergesort l2) /\ Permutation l2 (mergesort l2)
```

`destruct IHl0 as [IHs0 IHp0]` separa as duas partes da conjunção.

**Prova da ordenação:** `apply merge_correto; assumption` — direto de `IHs0` e `IHs1`.

**Prova da permutação — cadeia de 3 passos:**

```
h1::h2::l'
  ──(firstn_skipn)──▶  l1 ++ l2
  ──(IHp0, IHp1)────▶  mergesort l1 ++ mergesort l2
  ──(merge_permuta)──▶  merge(mergesort l1, mergesort l2)
```

**Passo 1:** `firstn_skipn n l : firstn n l ++ skipn n l = l`. `rewrite firstn_skipn` transforma `firstn ... ++ skipn ...` em `h1::h2::l'`, dando `Permutation (h1::h2::l') (h1::h2::l')` — resolvido por reflexividade.

**Passo 2:** `Permutation_app IHp0 IHp1` combina as permutações das duas metades em `Permutation (l1 ++ l2) (mergesort l1 ++ mergesort l2)`.

**Passo 3:** `merge_permuta` dá `Permutation (mergesort l1 ++ mergesort l2) (merge(mergesort l1, mergesort l2))` — diretamente.

---

## 11. Mapa de dependências

```
                  le_all_sorted ──┐
                                  ├──▶ merge_correto ──────────────┐
                  sorted_le_all ──┘         ▲                      │
                                            │                      │
                  merge_permuta ────────────┘         merge_permuta│
                                                                    │
                                                        mergesort_correto
```

- **`le_all_sorted`** e **`sorted_le_all`** → usados em `merge_correto` para raciocinar sobre ordenação da cabeça.
- **`merge_permuta`** → usados em `merge_correto` (para pertinência) e em `mergesort_correto` (para permutação final).
- **`merge_correto`** → usado em `mergesort_correto` (para ordenação no caso recursivo).

---

## 12. Referência rápida de sintaxe e táticas

### Construções do Rocq

| Construção | Significado |
|-----------|-------------|
| `Definition f x := e` | Define `f` como função/constante |
| `Function f x {measure m} := e. Proof. ... Qed.` | Função com terminação por medida |
| `Lemma nome : P. Proof. ... Qed.` | Enuncia e prova um lema |
| `Theorem nome : P. Proof. ... Qed.` | Equivalente a `Lemma` (para resultados principais) |
| `forall x, P x` | "Para todo `x`, vale `P x`" |
| `A -> B` | "Se `A`, então `B`" (implicação) |
| `A /\ B` | "A e B" (conjunção) |
| `match e with | p1 => e1 | ... end` | Casamento de padrões |
| `let x := e1 in e2` | Variável local `x` com valor `e1` |
| `h :: t` | Lista com cabeça `h` e cauda `t` |
| `[]` | Lista vazia |
| `l1 ++ l2` | Concatenação de listas |
| `fst p`, `snd p` | Primeiro e segundo componentes de um par |
| `x <=? y` | Comparação booleana (`bool`) |
| `x <= y` | Proposição de ordem |

### Táticas

| Tática | O que faz |
|--------|-----------|
| `intro x` / `intros x y` | Introduz variáveis e hipóteses |
| `apply H` | Aplica lema ou hipótese `H` ao objetivo |
| `exact H` | Fecha o objetivo com `H` exato |
| `assumption` | Fecha com alguma hipótese do contexto |
| `constructor` | Aplica o construtor adequado do tipo indutivo |
| `repeat constructor` | Aplica `constructor` repetidamente |
| `split` | Divide conjunção `A /\ B` em dois subobjetivos |
| `destruct H as [A B]` | Destrói `H : A /\ B` em `A` e `B` |
| `destruct l as [| h t]` | Divide lista em `[]` e `h::t` |
| `induction l as [| h t IH]` | Indução estrutural sobre `l` |
| `functional induction (f x)` | Indução seguindo a definição de `f` |
| `inversion H` | Extrai informação de uma hipótese indutiva |
| `simpl` / `simpl in H` / `simpl in *` | Simplifica por computação |
| `unfold nome` | Expande a definição de `nome` |
| `rewrite H` / `rewrite <- H` | Reescreve usando equação `H` |
| `lia` | Resolve inequações lineares sobre `nat` |
| `auto` | Busca automática de prova simples |
| `subst` | Substitui variável igual a outra |
| `eapply H` | Como `apply`, mas aceita metavariáveis |
| `enough P as H by tac` | Reduz objetivo a `P`, nomeia como `H` |

### Lemas de biblioteca usados

| Lema | Tipo | Onde é usado |
|------|------|--------------|
| `app_nil_r` | `l ++ [] = l` | `merge_permuta` caso base |
| `firstn_skipn` | `firstn n l ++ skipn n l = l` | `mergesort_correto` permutação |
| `in_app_or` | `In y (l ++ l') -> In y l \/ In y l'` | `merge_correto` |
| `Permutation_refl` | `Permutation l l` | casos base |
| `Permutation_sym` | `Perm l l' -> Perm l' l` | `merge_permuta` caso 4 |
| `Permutation_trans` | `Perm A B -> Perm B C -> Perm A C` | `merge_permuta`, `mergesort_correto` |
| `Permutation_in` | `Perm l l' -> In x l -> In x l'` | `merge_correto` |
| `Permutation_app` | `Perm l1 l1' -> Perm l2 l2' -> Perm (l1++l2) (l1'++l2')` | `mergesort_correto` |
| `Permutation_middle` | `Perm (a :: l ++ l') (l ++ a :: l')` | `merge_permuta` caso 4 |
| `perm_skip` | `Perm l l' -> Perm (h::l) (h::l')` | `merge_permuta` casos 3 e 4 |
| `Nat.leb_le` | `a <=? b = true <-> a <= b` | `merge_correto` |
| `Nat.leb_nle` | `a <=? b = false <-> ~(a <= b)` | `merge_correto` |
| `Nat.le_trans` | `a <= b -> b <= c -> a <= c` | `merge_correto` |
| `Nat.sub_lt` | `0 < m -> n <= m -> m - n < m` | terminação `skipn` |
| `Nat.le_div2_diag_l` | `div2 n <= n` | terminação |
| `Nat.lt_div2` | `0 < n -> div2 n < n` | terminação `firstn` |
| `length_firstn` | `length (firstn n l) = min n (length l)` | terminação |
| `length_skipn` | `length (skipn n l) = length l - n` | terminação |
