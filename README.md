# Formalização do Algoritmo Mergesort em Rocq

Este repositório contém o trabalho acadêmico de especificação e verificação formal do algoritmo de ordenação Mergesort utilizando o assistente de provas Rocq.

O objetivo principal deste projeto é atestar matematicamente a corretude do algoritmo, provando que, para qualquer lista de entrada, a lista de saída gerada pelo Mergesort está estritamente ordenada e é uma permutação perfeita da lista original (não há perda nem criação indevida de dados).

## Estrutura do Repositório

O repositório está organizado da seguinte forma:

- **`src/`**: Contém o código-fonte em Rocq com as provas formais.
  - `merge_sort.v`: O arquivo principal contendo as táticas de indução passo a passo e o atestado formal de corretude (sem uso de `Admitted`).
  - `merge_sort_commented.v`: Uma versão idêntica à de cima, mas rica em comentários didáticos linha a linha, detalhando as extrações lógicas e a motivação de cada prova e lema, com fins de estudo.
- **`latex/`**: Contém o código fonte e a compilação do relatório acadêmico.
  - `relatorio.tex` / `relatorio.pdf`: O documento textual contendo as justificativas, abstrações, regras de Inferência Natural das provas e relatos de desenvolvimento.
  - *(Nota: Uma cópia deste relatório final, renomeada com a minha matrícula, 202017020_relatorio_lc1.pdf, foi adicionada à raiz do projeto para facilitar a identificação e a avaliação).*
- **`guia_merge_sort.md`**: Um guia completo de apoio textual explicando cada bloco de função, lema e as dependências matemáticas entre eles, relacionando o código fonte direto com a teoria.
- **`merge_sort_old.v`** / **`merge_sort_professor.v`**: Arquivos de backup documentando as tentativas e as estruturas comprimidas originais do código.

> **Nota:** Todos os artefatos de documentação textual (guia, provas comentadas, relatórios LaTeX) visam facilitar a reprodutibilidade e compreensão humana das árvores matemáticas exigidas pelo compilador do Rocq.

## Ambiente de Desenvolvimento

Para a validação, visualização e compilação do projeto, o seguinte ambiente foi utilizado:

- **Assistente de Provas**: Rocq 9.1.1 (compatível com a infraestrutura e táticas padrão do Coq).
- **Editor**: Visual Studio Code, auxiliado pela extensão "VsCoq" vinculada diretamente ao binário do compilador (gestão de dependências pelo OPAM).
- **Compilação das Provas**: Pode ser verificada por meio do comando genérico de build:
  ```bash
  make coq
  ```
- **Documentação e Relatório**: Compilável via pdflatex (requer a biblioteca `coqdoc` para gerenciar as exportações base das anotações se aplicável), usando:
  ```bash
  make doc
  ```
