# Загрузка статьи в Zenodo: пошагово

Готовый пакет лежит в папке проекта `zenodo-s3-bekenstein/`:

- `s3_capacity_bekenstein_preprint.pdf`: статья (одна колонка, тот же текст, что в REVTeX);
- `sources.zip`: исходники LaTeX (REVTeX для журнала, версия препринта, `cite.bib`, `CITATION.cff`);
- `lean_proofs.zip`: все доказательства Lean, нужные статье, и инструкция по проверке;
- `zenodo_metadata.json`: название, аннотация, авторы, ключевые слова и связи;
- `MANIFEST.md`: контрольные суммы SHA-256 и исходный коммит.

## Шаги

1. Откройте https://zenodo.org и войдите. Удобнее всего через ORCID (кнопка «Log in with ORCID»).
2. Нажмите **New upload**.
3. **Files.** Перетащите три файла: PDF, `sources.zip`, `lean_proofs.zip`. Первым должен стоять PDF:
   Zenodo показывает его в предпросмотре.
4. **Resource type:** Publication → **Preprint**.
5. **Title:** скопируйте поле `title` из `zenodo_metadata.json`.
6. **Publication date:** 2026-12-16 (или дата загрузки).
7. **Creators** (порядок как во всех работах):
   1. Preece, Andrei, ORCID 0009-0004-5978-795X, Affiliation: Independent Researcher, Berlin;
   2. Batenin, Boris, ORCID 0009-0000-7027-8583, Affiliation: Independent Researcher, Berlin.
8. **Description:** скопируйте поле `description` из `zenodo_metadata.json`.
9. **Licenses:** рекомендую **Creative Commons Attribution 4.0 International (CC BY 4.0)**.
   Это стандарт для препринтов, и он совместим с arXiv. Решение за вами.
10. **Keywords:** скопируйте список `keywords`.
11. **Related works:**
    - «Is supplement to», DOI `10.5281/zenodo.21157317` (работа W060);
    - «Is supplemented by», URL `https://github.com/FBS3R/FBS3R-Research-Archive`.
12. **Version:** 1. **Language:** English.
13. Нажмите **Preview** и проверьте авторов, ORCID и лицензию.
14. Нажмите **Publish**. Сразу появится DOI вида `10.5281/zenodo.XXXXXXXX`.

## Что важно знать

- После публикации файлы в этой версии заменить нельзя. Исправления выходят как
  **New version** той же записи (DOI концепции общий, у каждой версии свой).
- Запись нельзя удалить самостоятельно. Поэтому перед Publish проверьте Preview.
- Пришлите мне DOI: я впишу его в `CITATION.cff`, `cite.bib` и письмо об endorsement.
- Дальше arXiv: инструкция и черновик письма в `ENDORSEMENT_REQUEST.md`.
