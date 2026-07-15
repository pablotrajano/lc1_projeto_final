(* begin hide *)
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import Recdef.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Sorted.
From Stdlib Require Import Permutation.

Print Term Sorted.
Print Term HdRel.

Check Sorted_cons.
Check Sorted_nil.
Check HdRel_nil.
Check HdRel_cons.

Set Warnings "-unused-pattern-matching-variable".
(* end hide *)

(*
   Como o Rocq exige que toda função recursiva termine, e a intercalação de duas listas não é uma recursão estrutural simples, eu criei a função matemática `len`. Ela simplesmente recebe um par de listas e calcula a soma dos comprimentos das duas listas juntas. Essa definição simples servirá como a métrica exata para eu provar, mais à frente, que a recursão do algoritmo sempre vai terminar.
*)
Definition len (p:list nat * list nat) := length (fst p) + length (snd p).

(*
   Este é o algoritmo de intercalação `merge`, responsável por juntar duas listas já ordenadas. Ele recebe um par de listas que chamamos de `p`. A anotação `{measure len p}` indica ao Rocq que a função vai avaliar o decréscimo usando a medida `len` no par `p`.
   O funcionamento se dá por um casamento de padrões (`match`) neste par: se a primeira lista for vazia e a segunda for `l2`, a função retorna `l2`. Se a primeira for `l1` e a segunda for vazia, retorna `l1`.
   Se ambas possuírem elementos, o padrão desmembra a primeira lista em uma cabeça `h1` e uma cauda `l1`, e a segunda lista em uma cabeça `h2` e uma cauda `l2`. Em seguida, comparo as duas cabeças com `if h1 <=? h2`. Se `h1` for menor ou igual, ele se torna a cabeça do resultado final e eu chamo o `merge` recursivamente passando a cauda `l1` e a segunda lista intacta `h2::l2`. Caso contrário (o `else`), `h2` assume a frente e a recursão segue com a primeira lista intacta `h1::l1` e a cauda `l2`.
   Na prova de terminação exigida pelo compilador logo abaixo, a tática `intros` traz para o contexto todas as variáveis geradas pelo próprio Rocq para aquele caso (como o par `p`, as listas, as cabeças `h1` e `h2`, as sub-caudas `l0` e `l3`, além da hipótese condicional). Ao usar `unfold len`, eu expando o cálculo (que pega o primeiro e o segundo elemento do par com `fst` e `snd`), e com o `simpl`, a simplificação mostra claramente que a nova soma de tamanhos perdeu a cabeça `h1` ou `h2` em relação à soma anterior. Por fim, a tática de aritmética `lia` fecha a prova demonstrando matematicamente que a inequação gerada é verdadeira e o tamanho de fato diminuiu.
*)
Function merge (p: list nat * list nat) {measure len p}:=
  match p with
  | ([], l2) => l2
  | (l1, []) => l1
  | (h1::l1, h2::l2) =>
      if h1 <=? h2
      then h1::(merge (l1,h2::l2))
      else h2::(merge (h1::l1,l2))
  end.
Proof.
  - intros p l1 l2 h1 l0 Hl1 h2 l3 Hl2 Hp Hcomp.
    unfold len.
    simpl.
    lia.
  - intros p l1 l2 h1 l0 Hl1 h2 l3 Hl2 Hp Hcomp.
    unfold len.
    simpl.
    lia.
Qed.

(*
   Entrando nas definições auxiliares, criei a propriedade `le_all`. O tipo nativo `Sorted` do Rocq analisa as listas comparando apenas um elemento com o próximo imediato. No entanto, na prova do `merge`, ao pegar o menor elemento de duas listas, eu preciso provar que ele é menor que absolutamente todos os elementos que restaram. A definição `le_all` constrói exatamente essa propriedade lógica, afirmando que um dado número `x` é menor ou igual a todo `y` que pertence à lista.
*)
Definition le_all x l := forall y, In y l -> x <= y.

(*
   O lema `le_all_sorted` une a minha definição `le_all` à definição nativa de lista ordenada do Rocq. A leitura dele é: "Se uma lista `l` já está ordenada (hipótese `Hl`) e um elemento `x` é menor ou igual a todos os elementos nela (hipótese `Hx`), a lista `x::l` (que é a inserção de `x` na cabeça) também está perfeitamente ordenada". Este lema é a base que eu utilizo para provar que a função `merge` mantém a ordenação final dos dados.
   Na prova em si, eu divido as possibilidades lógicas usando o `destruct l as [| h t]`, que separa a lista `l` no caso dela ser totalmente vazia ou dela ter uma cabeça `h` e cauda `t`. Para resolver as metas geradas, aplico diretamente as regras nativas `Sorted_cons` e `HdRel_cons` (ou `HdRel_nil` no caso vazio) que extraí no início do código, concluindo as relações triviais de que `x` é menor que `h` fornecendo a hipótese `Hx` e provando a ordem restante apenas passando o `exact Hl`.
*)
Lemma le_all_sorted: forall l x, Sorted le l -> le_all x l -> Sorted le (x :: l).
Proof.
  intros l x Hl Hx.
  destruct l as [| h t].
  - apply Sorted_cons.
    exact Hl.
    apply HdRel_nil.
  - apply Sorted_cons.
    exact Hl.
    apply HdRel_cons.
    apply Hx.
    left.
    reflexivity.
Qed.

(*
   O lema `sorted_le_all` faz exatamente o caminho inverso. Ele estabelece que: "Se a lista inteira `x::l` já está garantida como ordenada (hipótese `H`), então o elemento `x` é com certeza menor ou igual a todo `y` restante da lista `l`". Eu preciso desse lema para extrair informações verdadeiras durante as chamadas recursivas da intercalação.
   Iniciei esta etapa com uma prova clássica por indução na lista `l` usando `induction l as [| h t IH]`. A tática chave aqui é a `inversion H as [...]`, que permite "desmembrar" a hipótese de ordenação fornecida para extrair a propriedade explícita de que a cabeça `x` é menor que a nova cabeça `h` (que extraio como a hipótese `H_le`), e que o resto está ordenado (`H_sorted`). Após analisar as possibilidades do elemento procurado `y` ser igual a `h` ou estar dentro da cauda `t` (usando o `destruct Hy`), utilizo a hipótese indutiva `IH` e a tática `lia` para fechar o raciocínio via propriedade transitiva linear (se `x <= h` e `h <= y`, logo `x <= y`).
*)
Lemma sorted_le_all: forall l x, Sorted le (x :: l) -> le_all x l.
Proof.
  induction l as [| h t IH].
  - intros x H.
    unfold le_all.
    intros y Hy.
    inversion Hy.
  - intros x H.
    unfold le_all.
    intros y Hy.
    inversion H as [| ? ? H_sorted H_hd].
    subst.
    inversion H_hd as [| ? ? H_le].
    subst.
    destruct Hy as [Eq | In_t].
    + subst.
      exact H_le.
    + assert (le_all h t) as H_all_t.
      * apply IH.
        exact H_sorted.
      * unfold le_all in H_all_t.
        assert (h <= y) as H_h_y.
        -- apply H_all_t.
           exact In_t.
        -- lia.
Qed.

(*
   Este lema, `merge_permuta`, garante formalmente que a função `merge` jamais apaga um dado ou duplica números. Ele prova que o resultado de `merge(l1,l2)` é uma permutação exata da união (concatenação) das listas de entrada `l1 ++ l2`.
   Para construí-lo, generalizei a prova unindo as listas em um par `p` (com o comando `enough ... as H`) e utilizei a tática `functional induction (merge p)`. Essa tática é o segredo aqui, pois ela cria uma árvore matemática que abre quatro ramificações, imitando perfeitamente os passos lógicos do algoritmo computacional do `merge`. Para assegurar que alterar a ordem das cabeças `h1` e `h2` nos testes condicionais preserva a identidade dos dados, aplico a hipótese recursiva `IHl` e as regras de permutação da própria biblioteca, como o `perm_skip` (que ignora a cabeça que não mudou) e o `Permutation_trans` (para reorganizar o meio das listas através do lema interno `Permutation_middle`).
*)
Lemma merge_permuta: forall (l1 l2: list nat), Permutation (l1 ++ l2) (merge(l1,l2)).
Proof.
  enough (forall p : list nat * list nat, Permutation (fst p ++ snd p) (merge p)) as H.
  - intros l1 l2.
    exact (H (l1, l2)).
  - intro p.
    functional induction (merge p).
    + simpl.
      apply Permutation_refl.
    + simpl.
      rewrite app_nil_r.
      apply Permutation_refl.
    + simpl in *.
      apply perm_skip.
      exact IHl.
    + simpl in *.
      eapply Permutation_trans.
      * exact (Permutation_sym (Permutation_middle (h1::l1) l2 h2)).
      * apply perm_skip.
        exact IHl.
Qed.

(*
   O `merge_correto` é o coração da prova de ordenação. Ele certifica que juntar duas listas `l1` e `l2` (que possuem as propriedades de ordenação atestadas nas hipóteses `H1` e `H2`) usando o meu algoritmo resulta numa lista indubitavelmente ordenada. É aqui que todos os lemas anteriores convergem.
   Conduzindo a prova também com a tática `functional induction`, ao cair nos casos em que a cabeça `h1` é menor ou igual a `h2` (hipótese `e0`), eu invoco o lema de inserção `apply le_all_sorted` para atestar que escolher `h1` preserva a ordem na cabeça. Em seguida, conecto os elementos do resultado temporário de volta com as listas originais de entrada utilizando o lema de permutação que acabei de citar com `eapply Permutation_in`. Quando procuro um elemento genérico `y`, avalio de qual lista ele veio através do `in_app_or`, e o raciocínio é encadeado aplicando a regra transitiva do próprio Rocq `Nat.le_trans` juntamente com a extração da ordem provida pelo meu lema auxiliar `sorted_le_all`.
*)
Lemma merge_correto: forall l1 l2, Sorted le l1 -> Sorted le l2 -> Sorted le (merge (l1,l2)).
Proof.
  enough (forall p : list nat * list nat, Sorted le (fst p) -> Sorted le (snd p) -> Sorted le (merge p)) as H.
  - intros l1 l2.
    exact (H (l1, l2)).
  - intro p.
    functional induction (merge p).
    + simpl.
      intros H1 H2.
      exact H2.
    + simpl.
      intros H1 H2.
      exact H1.
    + simpl.
      intros H1 H2.
      apply le_all_sorted.
      * simpl in IHl.
        apply IHl.
        -- inversion H1.
           auto.
        -- exact H2.
      * intros y Hy.
        apply Nat.leb_le in e0.
        assert (In y (l1 ++ h2 :: l2)) as HIn.
        -- eapply Permutation_in.
           ++ apply Permutation_sym.
              exact (merge_permuta l1 (h2 :: l2)).
           ++ exact Hy.
        -- apply in_app_or in HIn as [HIn | HIn].
           ++ apply (sorted_le_all l1 h1 H1).
              exact HIn.
           ++ simpl in HIn.
              destruct HIn as [Eq | HIn].
              ** subst.
                 exact e0.
              ** apply Nat.le_trans with h2.
                 --- exact e0.
                 --- apply (sorted_le_all l2 h2 H2).
                     exact HIn.
    + simpl.
      intros H1 H2.
      apply le_all_sorted.
      * simpl in IHl.
        apply IHl.
        -- exact H1.
        -- inversion H2.
           auto.
      * intros y Hy.
        apply Nat.leb_nle in e0.
        assert (h2 <= h1) by lia.
        assert (In y ((h1 :: l1) ++ l2)) as HIn.
        -- eapply Permutation_in.
           ++ apply Permutation_sym.
              exact (merge_permuta (h1 :: l1) l2).
           ++ exact Hy.
        -- simpl in HIn.
           destruct HIn as [Eq | HIn].
           ++ subst.
              lia.
           ++ apply in_app_or in HIn as [HIn | HIn].
              ** apply Nat.le_trans with h1.
                 --- lia.
                 --- apply (sorted_le_all l1 h1 H1).
                     exact HIn.
              ** apply (sorted_le_all l2 h2 H2).
                 exact HIn.
Qed.

(*
   Chegando na reta final, apresento a função computacional `mergesort`. O padrão `match` avalia três casos na lista original `l`: vazia `[]`, unitária `[h]`, ou possuindo ao menos dois elementos na forma `h1::h2::l'`. Neste último caso, a função divide a lista ao meio: ela calcula a metade do tamanho salvando em `l1_half`, recorta o início (`l1` usando a função `firstn`) e o fim (`l2` usando `skipn`), e chama recursivamente a intercalação `merge` para as ordenações das duas metades.
   É importante ressaltar que essa função apenas executa a lógica. Para o compilador aceitar a recursão, eu realizo a prova de terminação obrigatória logo em seguida. Usando os lemas nativos `length_skipn` e `length_firstn` (que provam matematicamente o tamanho das metades na linguagem do Rocq), em conjunto com o `Nat.lt_div2` e a aritmética do `lia`, eu demonstro de forma inequívoca que dividir a lista `l` ao meio sempre resulta em duas partes de tamanhos estritamente menores que o original.
*)
Function mergesort (l: list nat) {measure length l} :=
  match l with
  | [] => []
  | [h] => [h]
  | h1::h2::l' =>

      let l1_half := Nat.div2 (length l) in
      let l1 := firstn l1_half l in
      let l2 := skipn l1_half l in
      merge(mergesort l1 , mergesort l2)
  end.
Proof.
  - intros.
    rewrite length_skipn.
    apply Nat.sub_lt.
    + apply Nat.le_div2_diag_l.
    + simpl.
      apply Nat.lt_0_succ.
  - intros.
    rewrite length_firstn.
    apply Nat.le_lt_trans with (Nat.div2 (length (h1 :: h2 :: l'))).
    + lia.
    + apply Nat.lt_div2.
      simpl.
      lia.
Qed.

(*
   Para concluir, o `mergesort_correto` é o teorema que certifica e junta todo esse trabalho. Ele é a garantia matemática final de que a lista produzida pelo algoritmo `mergesort` está perfeitamente ordenada (propriedade `Sorted`) E é uma permutação exata (`Permutation`) da lista original `l`.
   Para estruturar essa validação também guiada pelo `functional induction`, eu divido a prova deste operador lógico "E" (`/\`) nos dois sub-objetivos matemáticos utilizando a tática `split`. Na via da ordenação, após extrair as garantias recursivas `IHs0` e `IHs1`, eu simplesmente invoco o meu lema central com `apply merge_correto`. Na via da permutação (agora operando com as garantias recursivas `IHp0` e `IHp1`), utilizo a regra de transitividade `Permutation_trans`, conectando a união ordenada das metades da lista (via `Permutation_app`) com o nosso lema inicial de intercalação `merge_permuta`.
   O arquivo inteiro finaliza com o `Qed`, sem nenhuma marcação de hipótese pendente, que é o famigerado `Admitted`. Isso significa que o núcleo matemático do assistente de provas atestou integralmente que todas as variáveis se encaixam e que este algoritmo de ordenação está formalmente correto e 100% livre de bugs lógicos.
*)
Theorem mergesort_correto: forall l, Sorted le (mergesort l) /\ Permutation l (mergesort l).
Proof.
  intro l.
  functional induction (mergesort l).
  - split.
    + constructor.
    + constructor.
  - split.
    + constructor.
      * constructor.
      * constructor.
    + apply Permutation_refl.
  - destruct IHl0 as [IHs0 IHp0].
    destruct IHl1 as [IHs1 IHp1].
    split.
    + apply merge_correto.
      * exact IHs0.
      * exact IHs1.
    + apply Permutation_trans with (firstn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l') ++ skipn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l')).
      * rewrite firstn_skipn.
        apply Permutation_refl.
      * apply Permutation_trans with (mergesort (firstn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l')) ++ mergesort (skipn (Nat.div2 (length (h1::h2::l'))) (h1::h2::l'))).
        -- apply Permutation_app.
           ++ exact IHp0.
           ++ exact IHp1.
        -- apply merge_permuta.
Qed.

